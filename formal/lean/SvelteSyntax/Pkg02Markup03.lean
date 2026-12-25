/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the tags of regular elements
  (sec-elements-syntax). What a start tag and an end tag at a position are (`TagAt`, `EndTagAt`), the
  table of the elements that a start tag closes (sec-closed-by-start-tag), and the lookaheads of the
  production `RegularElement` in these terms: which alternative reads an element is decided by its tag
  name alone.
-/
import SvelteSyntax.Pkg02Markup03Env
import SvelteSyntax.Pkg02Markup02Build
import SvelteSyntax.Pkg15Components01Element
import SvelteSyntax.Pkg02Markup01Ends

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_any inv_ref inv_capture inv_seq inv_choice
  inv_plus inv_and inv_not inv_seq_some litAt_get slice_get NameAt nameEnds name_match end_match)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName nameFrom)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)

variable {S : Array Nat} {X : Ext}

/-! ## Names -/

theorem isNameEnd_eq (c : Nat) : isNameEnd c = inRanges c nameEnds := Pkg15Components01.nameEnd_iff c

theorem nameStop_iff {m : Nat} : NameStop S m ↔ ¬ NameAt S m := by
  constructor
  · rintro h ⟨c, hc, hn⟩
    have := h c hc
    rw [isNameEnd_eq, hn] at this; cases this
  · intro h c hc
    cases hn : isNameEnd c with
    | true => rfl
    | false => exact absurd ⟨c, hc, by rw [← isNameEnd_eq, hn]⟩ h

/-- A start tag with the tag name `w` begins at `a` (sec-elements-syntax): `<`, immediately followed by
    `w`, which is not empty and holds no white space, `/` or `>`, and which ends there. -/
structure TagAt (S : Array Nat) (a : Nat) (w : List Nat) : Prop where
  lt : S[a]? = some 60
  ne : w ≠ []
  name : litAt S false w (a + 1) = true
  chars : ∀ c ∈ w, isNameEnd c = false
  stop : NameStop S (a + 1 + w.length)

/-- Two names that begin at the same place and end there are the same (sec-elements-syntax). -/
theorem name_unique {v w : List Nat} {a : Nat} (hv : litAt S false v a = true) (hw : litAt S false w a = true)
    (cv : ∀ c ∈ v, isNameEnd c = false) (cw : ∀ c ∈ w, isNameEnd c = false)
    (sv : NameStop S (a + v.length)) (sw : NameStop S (a + w.length)) : v = w := by
  have key : ∀ {v w : List Nat}, litAt S false w a = true → (∀ c ∈ w, isNameEnd c = false) →
      NameStop S (a + v.length) → w.length ≤ v.length := by
    intro v w hw cw sv
    apply Classical.byContradiction
    intro h
    have := litAt_get.mp hw v.length (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at this
    have h2 := sv _ this
    rw [cw _ (List.getElem_mem _)] at h2; cases h2
  have hl : v.length = w.length := Nat.le_antisymm (key hv cv sw) (key hw cw sv)
  apply List.ext_getElem?
  intro k
  rcases Nat.lt_or_ge k v.length with hk | hk
  · rw [← litAt_get.mp hv k hk, ← litAt_get.mp hw k (by omega)]
  · rw [List.getElem?_eq_none hk, List.getElem?_eq_none (by omega)]

/-- A position has at most one start tag. -/
theorem TagAt.unique {a : Nat} {v w : List Nat} (x : TagAt S a v) (y : TagAt S a w) : v = w :=
  name_unique x.name y.name x.chars y.chars x.stop y.stop

theorem slice_length {i j : Nat} (h : ∀ m, i ≤ m → m < j → NameAt S m) : (slice S i j).length = j - i := by
  unfold slice
  rw [Array.length_toList, Array.size_extract]
  rcases Nat.lt_or_ge i j with hl | hl
  · obtain ⟨c, hc, -⟩ := h (j - 1) (by omega) (by omega)
    have := (Array.getElem?_eq_some_iff.mp hc).1
    omega
  · omega

/-- The name that `ElementName` reads after `<` (sec-elements-syntax). -/
theorem tagAt_of_run {a e : Nat} (hlt : S[a]? = some 60) (h1 : a + 1 < e)
    (h2 : ∀ m, a + 1 ≤ m → m < e → NameAt S m) (h3 : ¬ NameAt S e) :
    TagAt S a (slice S (a + 1) e) ∧ (slice S (a + 1) e).length = e - (a + 1) := by
  have hl := slice_length h2
  refine ⟨⟨hlt, ?_, ?_, ?_, ?_⟩, hl⟩
  · intro h; rw [h] at hl; simp at hl; omega
  · apply litAt_get.mpr
    intro k hk
    rw [slice_get, ite_eq_left (by omega)]
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨d, hd, hn⟩ := h2 (a + 1 + k) (by omega) (by omega)
    have := slice_get (S := S) (a + 1) e k
    rw [ite_eq_left (by omega), hd, List.getElem?_eq_getElem hk] at this
    rw [Option.some.inj this, isNameEnd_eq, hn]
  · rw [hl, show a + 1 + (e - (a + 1)) = e by omega]; exact nameStop_iff.mpr h3

/-- The name that is read after the `</` of an end tag (`Pkg15Components01.endName`) is `w` exactly
    when `w` is there and ends there. -/
theorem endName_iff {t : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) :
    endName S t = w ↔ litAt S false w (t + 2) = true ∧ NameStop S (t + 2 + w.length) := by
  have key : ∀ n i, S.size ≤ i + n → litAt S false (nameFrom S n i) i = true ∧
      NameStop S (i + (nameFrom S n i).length) ∧ ∀ c ∈ nameFrom S n i, isNameEnd c = false := by
    intro n
    induction n with
    | zero =>
      intro i hi
      refine ⟨rfl, ?_, by simp [nameFrom]⟩
      intro c hc
      have := (Array.getElem?_eq_some_iff.mp hc).1
      simp [nameFrom] at this; omega
    | succ n ih =>
      intro i hi
      unfold nameFrom
      split
      · rename_i c hc
        split
        · rename_i hn
          refine ⟨rfl, ?_, by simp⟩
          intro d hd
          simp only [List.length_nil, Nat.add_zero, hc, Option.some.injEq] at hd
          rw [← hd]; exact hn
        · rename_i hn
          obtain ⟨h1, h2, h3⟩ := ih (i + 1) (by omega)
          refine ⟨Pkg09ControlFlow01.litAt_cons.mpr ⟨hc, h1⟩, ?_, ?_⟩
          · rw [List.length_cons, show i + ((nameFrom S n (i + 1)).length + 1) =
              i + 1 + (nameFrom S n (i + 1)).length by omega]
            exact h2
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · simpa using hn
            · exact h3 d hd
      · rename_i hc
        refine ⟨rfl, ?_, by simp⟩
        intro d hd
        simp only [List.length_nil, Nat.add_zero, hc] at hd; cases hd
  obtain ⟨h1, h2, h3⟩ := key S.size (t + 2) (by omega)
  constructor
  · rintro rfl; exact ⟨h1, h2⟩
  · rintro ⟨h4, h5⟩; exact name_unique h1 h4 h3 hw h2 h5

/-! ## The literals of a lookahead -/

/-- The literals of a choice of literals, each with whether it is compared case-insensitively
    (sec-elements-syntax: `RegularElementVoidName` and the other names of the lookaheads). -/
def words : Expr → Option (List (List Nat × Bool))
  | .lit cs ci => some [(cs, ci)]
  | .choice a b => match words a, words b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | _ => none

/-- Whether the name `w` is one of the literals. -/
def isWord (w : List Nat) (ls : List (List Nat × Bool)) : Bool :=
  ls.any fun l => if l.2 then w.map lowerAscii == l.1.map lowerAscii else w == l.1

/-- What is needed of the literals of a lookahead: they are names, and none is a proper prefix of a
    later one, so that the ordered choice finds the name (sec-match step 8). -/
def wordsOk : List (List Nat × Bool) → Bool
  | [] => true
  | l :: ls => !l.1.isEmpty && l.1.all (fun c => !isNameEnd c) &&
      ls.all (fun m => !(l.1.map lowerAscii).isPrefixOf (m.1.map lowerAscii) || l.1.length == m.1.length) &&
      wordsOk ls

theorem litAt_ci {ci : Bool} {cs : List Nat} : ∀ {i : Nat}, litAt S ci cs i = true ↔
    ∀ k (hk : k < cs.length), ∃ d, S[i + k]? = some d ∧
      if ci then lowerAscii d = lowerAscii cs[k] else d = cs[k] := by
  induction cs with
  | nil => intro i; simp [litAt]
  | cons c cs ih =>
    intro i
    unfold litAt
    constructor
    · intro h k hk
      split at h
      · rename_i d hd
        simp only [Bool.and_eq_true] at h
        cases k with
        | zero => exact ⟨d, hd, by cases ci <;> simpa using h.1⟩
        | succ k =>
          obtain ⟨d', h1, h2⟩ := (ih.mp h.2) k (by simpa using hk)
          exact ⟨d', by rw [← h1]; congr 1; omega, by simpa using h2⟩
      · cases h
    · intro h
      obtain ⟨d, h1, h2⟩ := h 0 (by simp)
      simp only [Nat.add_zero] at h1
      rw [h1]
      simp only [Bool.and_eq_true]
      refine ⟨by cases ci <;> simpa using h2, ih.mpr fun k hk => ?_⟩
      obtain ⟨d', h3, h4⟩ := h (k + 1) (by simpa using hk)
      exact ⟨d', by rw [← h3]; congr 1; omega, by simpa using h4⟩

/-- A literal of the length of the name `w` that is at its place is `w`, up to case where it is
    compared case-insensitively. -/
theorem litAt_word {w l : List Nat} {ci : Bool} {a : Nat} (hw : litAt S false w a = true)
    (hl : l.length = w.length) : litAt S ci l a = true ↔
      (if ci then w.map lowerAscii == l.map lowerAscii else w == l) = true := by
  rw [litAt_ci]
  have hw := litAt_ci.mp hw
  constructor
  · intro h
    have key : ∀ k (h1 : k < w.length) (h2 : k < l.length),
        if ci then lowerAscii w[k] = lowerAscii l[k] else w[k] = l[k] := by
      intro k h1 h2
      obtain ⟨d, hd, h3⟩ := h k h2
      obtain ⟨d', hd', h4⟩ := hw k h1
      rw [hd] at hd'; cases hd'
      simp only [Bool.false_eq_true, ite_false] at h4
      subst h4; exact h3
    cases ci with
    | true =>
      simp only [ite_true] at key ⊢
      simp only [beq_iff_eq]
      apply List.ext_getElem (by simp [hl])
      intro k h1 h2
      simp only [List.getElem_map]
      exact key k (by simpa using h1) (by simpa using h2)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at key ⊢
      simp only [beq_iff_eq]
      exact List.ext_getElem hl.symm key
  · intro h k hk
    obtain ⟨d, hd, h4⟩ := hw k (by omega)
    simp only [Bool.false_eq_true, ite_false] at h4
    refine ⟨d, hd, ?_⟩
    cases ci with
    | true =>
      simp only [ite_true, beq_iff_eq] at h ⊢
      have := congrArg (·[k]?) h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (show k < w.length by omega), Option.map_some, Option.some.injEq] at this
      rw [h4]; exact this
    | false =>
      simp only [Bool.false_eq_true, ite_false, beq_iff_eq] at h ⊢
      subst h; exact h4

/-- A choice of literals takes the first that is there (sec-match step 8). -/
theorem words_match {e : Expr} : ∀ {ls a Γ r}, words e = some ls → MatchT grammar S X e a Γ r →
    (r = none ∧ ∀ l ∈ ls, litAt S l.2 l.1 a = false) ∨
    ∃ pre l post, ls = pre ++ l :: post ∧ r = some (a + l.1.length, Γ, []) ∧ litAt S l.2 l.1 a = true ∧
      ∀ x ∈ pre, litAt S x.2 x.1 a = false := by
  induction e with
  | lit cs ci =>
    intro ls a Γ r hl h
    cases hl
    have := inv_lit h
    unfold litStep at this
    split at this
    · rename_i hh; subst this; exact .inr ⟨[], (cs, ci), [], rfl, rfl, hh, by simp⟩
    · rename_i hh; subst this; exact .inl ⟨rfl, by simpa using hh⟩
  | choice a b iha ihb =>
    intro ls p Γ r hl h
    unfold words at hl
    split at hl
    · rename_i x y hx hy
      cases hl
      rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨h1, h2⟩
      · clear h
        subst hq
        rcases iha hx h1 with ⟨h, -⟩ | ⟨pre, l, post, rfl, h3, h4, h5⟩
        · cases h
        · exact .inr ⟨pre, l, post ++ y, by simp, h3, h4, h5⟩
      · have h1 := (iha hx h1).resolve_right (by rintro ⟨_, _, _, _, h, _⟩; cases h)
        rcases ihb hy h2 with ⟨h, h3⟩ | ⟨pre, l, post, rfl, h3, h4, h5⟩
        · refine .inl ⟨h, fun l hl => ?_⟩
          rcases List.mem_append.mp hl with hl | hl
          · exact h1.2 l hl
          · exact h3 l hl
        · refine .inr ⟨x ++ pre, l, post, by simp, h3, h4, fun z hz => ?_⟩
          rcases List.mem_append.mp hz with hz | hz
          · exact h1.2 z hz
          · exact h5 z hz
    · cases hl
  | _ => intro ls a Γ r hl; cases hl

theorem nameEnd_lower (d : Nat) : isNameEnd (lowerAscii d) = isNameEnd d := by
  unfold lowerAscii
  split
  · rename_i h
    have h1 : ∀ c, 65 ≤ c → c ≤ 122 → isNameEnd c = false := by
      intro c h1 h2
      rw [isNameEnd_eq]
      simp only [inRanges, nameEnds, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [h1 d h.1 (by omega), h1 (d + 32) (by omega) (by omega)]
  · rfl

/-- The literal that is at a place has only code points of names. -/
theorem word_run {l : List Nat} {ci : Bool} {a : Nat} (hc : l.all (fun c => !isNameEnd c) = true)
    (h : litAt S ci l a = true) : ∀ m, a ≤ m → m < a + l.length → NameAt S m := by
  intro m h1 h2
  obtain ⟨d, hd, h3⟩ := litAt_ci.mp h (m - a) (by omega)
  rw [show a + (m - a) = m by omega] at hd
  refine ⟨d, hd, ?_⟩
  have := List.all_eq_true.mp hc _ (List.getElem_mem (l := l) (n := m - a) (by omega))
  rw [← isNameEnd_eq, ← nameEnd_lower]
  simp only [Bool.not_eq_true'] at this
  cases ci with
  | true => simp only [ite_true] at h3; rw [h3, nameEnd_lower]; exact this
  | false => simp only [Bool.false_eq_true, ite_false] at h3; rw [h3, nameEnd_lower]; exact this

theorem wordsOk_mem {ls : List (List Nat × Bool)} (h : wordsOk ls = true) :
    ∀ l ∈ ls, l.1 ≠ [] ∧ l.1.all (fun c => !isNameEnd c) = true := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
    simp only [wordsOk, Bool.and_eq_true] at h
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨by simpa using h.1.1.1, h.1.1.2⟩
    · exact ih h.2 l hl

theorem wordsOk_split {l : List Nat × Bool} {post : List (List Nat × Bool)} : ∀ {pre : List (List Nat × Bool)},
    wordsOk (pre ++ l :: post) = true → ∀ m ∈ post,
      (l.1.map lowerAscii).isPrefixOf (m.1.map lowerAscii) = true → l.1.length = m.1.length := by
  intro pre
  induction pre with
  | nil =>
    intro h m hm hp
    simp only [List.nil_append, wordsOk, Bool.and_eq_true] at h
    have := List.all_eq_true.mp h.1.2 m hm
    simpa [hp] using this
  | cons x pre ih =>
    intro h
    simp only [List.cons_append, wordsOk, Bool.and_eq_true] at h
    exact ih h.2

/-- **A lookahead for a tag name** (sec-elements-syntax): `L ElementNameEnd`, with the literals `ls`,
    matches at the name `w` exactly when `w` is one of the literals. -/
theorem word_guard {L : Expr} {ls : List (List Nat × Bool)} (hL : words L = some ls) (hok : wordsOk ls = true)
    {a : Nat} {Γ : Env} {r} (h : MatchT grammar S X (.seq L (.ref NT.ElementNameEnd)) a Γ r) :
    (∀ w, litAt S false w a = true → (∀ c ∈ w, isNameEnd c = false) → NameStop S (a + w.length) →
      (r.isSome = true ↔ isWord w ls = true)) ∧
    (r.isSome = true → ∃ e, a < e ∧ (∀ m, a ≤ m → m < e → NameAt S m) ∧ ¬ NameAt S e) := by
  rcases inv_seq h with ⟨h1, rfl⟩ | ⟨j, Γ₁, ts, r', h1, h2, rfl⟩
  · refine ⟨fun w hw _ _ => ?_, by simp⟩
    rcases words_match hL h1 with ⟨-, hn⟩ | ⟨_, _, _, _, h, _⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hi
      obtain ⟨l, hl, hi⟩ := List.any_eq_true.mp hi
      have hlen : l.1.length = w.length := by
        split at hi
        · have := congrArg List.length (beq_iff_eq.mp hi); simpa using this.symm
        · rw [beq_iff_eq.mp hi]
      have := hn l hl
      rw [(litAt_word hw hlen).mpr hi] at this
      cases this
    · cases h
  · rcases words_match hL h1 with ⟨h, -⟩ | ⟨pre, l, post, rfl, h3, h4, h5⟩
    · cases h
    · cases h3
      have hm := wordsOk_mem hok l (by simp)
      have hrun := word_run hm.2 h4
      rw [Option.isSome_map]
      have hend := end_match h2
      refine ⟨fun w hw hc hs => ?_, fun h => ⟨_, ?_, hrun, hend.mp h⟩⟩
      · have hle : l.1.length ≤ w.length := by
          apply Classical.byContradiction
          intro hh
          exact absurd (hrun (a + w.length) (by omega) (by omega)) (nameStop_iff.mp hs)
        constructor
        · intro h
          have hge : w.length ≤ l.1.length := by
            apply Classical.byContradiction
            intro hh
            apply hend.mp h
            have := litAt_get.mp hw l.1.length (by omega)
            rw [List.getElem?_eq_getElem (by omega)] at this
            exact ⟨_, this, by rw [← isNameEnd_eq]; exact hc _ (List.getElem_mem _)⟩
          exact List.any_eq_true.mpr ⟨l, by simp, (litAt_word hw (by omega)).mp h4⟩
        · intro h
          obtain ⟨m, hm', hi⟩ := List.any_eq_true.mp h
          have hlen : m.1.length = w.length := by
            split at hi
            · have := congrArg List.length (beq_iff_eq.mp hi); simpa using this.symm
            · rw [beq_iff_eq.mp hi]
          have hat := (litAt_word (ci := m.2) hw hlen).mpr hi
          have heq : l.1.length = m.1.length := by
            rcases List.mem_append.mp hm' with hp | hp
            · rw [h5 m hp] at hat; cases hat
            · rcases List.mem_cons.mp hp with rfl | hp
              · rfl
              · refine wordsOk_split hok m hp ?_
                rw [List.isPrefixOf_iff_prefix, List.prefix_iff_getElem?]
                intro k hk
                simp only [List.length_map] at hk
                obtain ⟨d, hd, g1⟩ := litAt_ci.mp h4 k hk
                obtain ⟨d', hd', g2⟩ := litAt_ci.mp hat k (by omega)
                rw [hd] at hd'; cases hd'
                have low : ∀ {ci : Bool} {x y : Nat}, (if ci then lowerAscii x = lowerAscii y else x = y) →
                    lowerAscii x = lowerAscii y := by
                  intro ci x y h; cases ci with
                  | true => exact h
                  | false => simp only [Bool.false_eq_true, ite_false] at h; rw [h]
                rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, List.getElem_map,
                  ← low g1, ← low g2]
          rw [hend, show a + l.1.length = a + w.length by omega]
          exact nameStop_iff.mp hs
      · have := List.length_pos_iff.mpr hm.1; omega

end SvelteSyntax.Pkg02Markup03
