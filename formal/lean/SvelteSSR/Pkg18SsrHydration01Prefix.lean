/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: what `Api.hasDashDash` decides
  (api.render.id-prefix-invalid).

  RenderComponent (`Api.renderComponent`) tests the `idPrefix` option with `hasDashDash`, which
  counts the parts that `String.splitOn "--"` gives. `hasDashDash_iff` proves that this is the
  condition of the specification: the String contains `--`, that is, it is `a ++ "--" ++ b` for
  some Strings `a` and `b`.
-/
import SvelteSSR.FullApi

namespace SvelteSSR.Pkg18SsrHydration01

open String (Pos.Raw)

/-- The number of bytes of the UTF-8 encoding of a list of characters. -/
def len8 : List Char → Nat
  | [] => 0
  | c :: cs => c.utf8Size + len8 cs

theorem len8_append (a b : List Char) : len8 (a ++ b) = len8 a + len8 b := by
  induction a with
  | nil => simp [len8]
  | cons c a ih => simp [len8, ih]; omega

theorem byteSize_ofList (l : List Char) : (String.ofList l).utf8ByteSize = len8 l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [String.ofList_cons]; simp [ih, len8]

theorem getAux_at (pre post : List Char) (i : Nat) :
    Pos.Raw.utf8GetAux (pre ++ post) ⟨i⟩ ⟨i + len8 pre⟩ = Pos.Raw.utf8GetAux post ⟨i + len8 pre⟩ ⟨i + len8 pre⟩ := by
  induction pre generalizing i with
  | nil => simp [len8]
  | cons c pre ih =>
    have hc := c.utf8Size_pos
    have hne : (⟨i⟩ : Pos.Raw) ≠ ⟨i + len8 (c :: pre)⟩ := by
      intro h; simp only [Pos.Raw.mk.injEq, len8] at h; omega
    simp only [List.cons_append, Pos.Raw.utf8GetAux, hne, ite_false]
    have := ih (i + c.utf8Size)
    simp only [len8]
    rw [show i + (c.utf8Size + len8 pre) = i + c.utf8Size + len8 pre by omega]
    exact this

/-- The character at the position after `pre`. -/
theorem get_at (pre post : List Char) (c : Char) :
    Pos.Raw.get (String.ofList (pre ++ c :: post)) ⟨len8 pre⟩ = c := by
  have := getAux_at pre (c :: post) 0
  simp only [Nat.zero_add] at this
  simp only [Pos.Raw.get, String.toList_ofList]
  exact this.trans (by simp [Pos.Raw.utf8GetAux])

theorem atEnd_at (pre post : List Char) :
    Pos.Raw.atEnd (String.ofList (pre ++ post)) ⟨len8 pre⟩ = post.isEmpty := by
  simp only [Pos.Raw.atEnd, byteSize_ofList, len8_append]
  cases post with
  | nil => simp [len8]
  | cons c post => have := c.utf8Size_pos; simp [len8]; omega

theorem next_at (pre post : List Char) (c : Char) :
    Pos.Raw.next (String.ofList (pre ++ c :: post)) ⟨len8 pre⟩ = ⟨len8 (pre ++ [c])⟩ := by
  simp only [Pos.Raw.next, get_at, len8_append, len8, Nat.add_zero]
  rfl

/-- Whether a list of characters contains two adjacent hyphens. -/
def dd : List Char → Bool
  | '-' :: '-' :: _ => true
  | _ :: cs => dd cs
  | [] => false

theorem dd_iff : ∀ (l : List Char), dd l = true ↔ ∃ a b, l = a ++ '-' :: '-' :: b
  | [] => by simp [dd]
  | c :: cs => by
    unfold dd
    split
    · rename_i b h
      cases h
      simp only [true_iff]
      exact ⟨[], b, rfl⟩
    · rename_i d ds hne h
      cases h
      rw [dd_iff cs]
      constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨c :: a, b, rfl⟩
      · rintro ⟨a, b, h⟩
        cases a with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl (hne b rfl)
        | cons x a => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨a, b, h.2⟩
    · rename_i h; cases h

theorem dd_cons_ne (c : Char) (cs : List Char) (h : c ≠ '-') : dd (c :: cs) = dd cs := by
  cases hd : dd cs with
  | true =>
    obtain ⟨a, b, rfl⟩ := (dd_iff cs).mp hd
    exact (dd_iff _).mpr ⟨c :: a, b, rfl⟩
  | false =>
    cases hc : dd (c :: cs) with
    | false => rfl
    | true =>
      obtain ⟨a, b, h'⟩ := (dd_iff _).mp hc
      cases a with
      | nil => simp at h'; exact absurd h'.1 h
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h'
        rw [(dd_iff cs).mpr ⟨a, b, h'.2⟩] at hd; cases hd

theorem dash_get0 : Pos.Raw.get "--" ⟨0⟩ = '-' := get_at [] ['-'] '-'
theorem dash_get1 : Pos.Raw.get "--" ⟨1⟩ = '-' := get_at ['-'] [] '-'
theorem dash_next0 : Pos.Raw.next "--" ⟨0⟩ = ⟨1⟩ := next_at [] ['-'] '-'
theorem dash_next1 : Pos.Raw.next "--" ⟨1⟩ = ⟨2⟩ := next_at ['-'] [] '-'
theorem dash_end1 : Pos.Raw.atEnd "--" ⟨1⟩ = false := atEnd_at ['-'] ['-']
theorem dash_end2 : Pos.Raw.atEnd "--" ⟨2⟩ = true := atEnd_at ['-', '-'] []

/-- What `splitOnAux` does with the rest `post` of a String, with nothing of the separator matched. -/
def Splits0 (post : List Char) : Prop :=
  ∀ (pre : List Char) (b : Pos.Raw) (r : List String),
    r.length + 1 ≤ (String.splitOnAux (String.ofList (pre ++ post)) "--" b ⟨len8 pre⟩ ⟨0⟩ r).length ∧
    (r.length + 1 < (String.splitOnAux (String.ofList (pre ++ post)) "--" b ⟨len8 pre⟩ ⟨0⟩ r).length ↔
      dd post = true)

/-- What it does after one hyphen. -/
def Splits1 (post : List Char) : Prop :=
  ∀ (pre : List Char) (b : Pos.Raw) (r : List String),
    r.length + 1 ≤ (String.splitOnAux (String.ofList (pre ++ '-' :: post)) "--" b
      ⟨len8 (pre ++ ['-'])⟩ ⟨1⟩ r).length ∧
    (r.length + 1 < (String.splitOnAux (String.ofList (pre ++ '-' :: post)) "--" b
      ⟨len8 (pre ++ ['-'])⟩ ⟨1⟩ r).length ↔ dd ('-' :: post) = true)

theorem splits1_of (post : List Char) (h0 : Splits0 post)
    (ht : ∀ c cs, post = c :: cs → Splits0 cs) : Splits1 post := by
  intro pre b r
  have e : pre ++ '-' :: post = (pre ++ ['-']) ++ post := by simp
  rw [String.splitOnAux]
  cases post with
  | nil =>
    have h := atEnd_at (pre ++ ['-']) []
    rw [List.append_nil] at h
    rw [h]
    simp [dd]
  | cons c cs =>
    rw [e, atEnd_at, get_at, next_at, dash_get1, dash_next1]
    simp only [dash_end2, List.isEmpty_cons, Bool.false_eq_true, ite_false, beq_iff_eq, ite_true]
    by_cases hc : c = '-'
    · subst hc
      simp only [ite_true]
      have := ht _ _ rfl (pre ++ ['-'] ++ ['-']) ⟨len8 (pre ++ ['-'] ++ ['-'])⟩
        (Pos.Raw.extract (String.ofList (pre ++ ['-'] ++ '-' :: cs)) b
          (Pos.Raw.unoffsetBy ⟨len8 (pre ++ ['-'] ++ ['-'])⟩ ⟨2⟩) :: r)
      rw [show pre ++ ['-'] ++ ['-'] ++ cs = pre ++ ['-'] ++ '-' :: cs by simp] at this
      have h1 := this.1
      simp only [List.length_cons, show (⟨0⟩ : Pos.Raw) = 0 from rfl] at h1
      exact ⟨by omega, iff_of_true (by omega) rfl⟩
    · simp only [hc, ite_false]
      have hp : Pos.Raw.next (String.ofList (pre ++ ['-'] ++ c :: cs))
          (Pos.Raw.unoffsetBy ⟨len8 (pre ++ ['-'])⟩ ⟨1⟩) = ⟨len8 (pre ++ ['-'])⟩ := by
        have h1 : Pos.Raw.unoffsetBy ⟨len8 (pre ++ ['-'])⟩ ⟨1⟩ = ⟨len8 pre⟩ := by
          simp only [Pos.Raw.unoffsetBy, len8_append, len8]
          have : Char.utf8Size '-' = 1 := by decide
          simp [this]
        rw [h1, ← e]
        exact next_at pre (c :: cs) '-'
      rw [hp]
      have := h0 (pre ++ ['-']) b r
      refine ⟨this.1, this.2.trans ?_⟩
      have hd : dd ('-' :: c :: cs) = dd (c :: cs) := by
        conv => lhs; unfold dd
        split
        · rename_i h; simp at h; exact absurd h.1 hc
        · rename_i h; simp at h; obtain ⟨-, rfl⟩ := h; rfl
        · rename_i h; cases h
      rw [hd]

theorem splits0 : ∀ (post : List Char), Splits0 post
  | [] => by
    intro pre b r
    rw [String.splitOnAux, atEnd_at]
    simp [dd]
  | c :: cs => by
    intro pre b r
    have ih := splits0 cs
    rw [String.splitOnAux, atEnd_at, get_at, next_at, dash_get0, dash_next0]
    simp only [dash_end1, List.isEmpty_cons, Bool.false_eq_true, ite_false, beq_iff_eq]
    by_cases hc : c = '-'
    · subst hc
      simp only [ite_true]
      exact splits1_of cs ih (fun c' cs' h => by subst h; exact splits0 cs') pre b r
    · simp only [hc, ite_false]
      have hp : Pos.Raw.next (String.ofList (pre ++ c :: cs)) (Pos.Raw.unoffsetBy ⟨len8 pre⟩ ⟨0⟩) =
          ⟨len8 (pre ++ [c])⟩ := by
        simp only [Pos.Raw.unoffsetBy, Nat.sub_zero]
        exact next_at pre cs c
      rw [hp]
      have := ih (pre ++ [c]) b r
      rw [show pre ++ [c] ++ cs = pre ++ c :: cs by simp] at this
      rw [dd_cons_ne c cs hc]
      exact this

/-- **`Api.hasDashDash` is "contains `--`"** (api.render.id-prefix-invalid, sec-rendercomponent
    step 1): the check of RenderComponent holds of a String exactly when it is `a ++ "--" ++ b`
    for some Strings `a` and `b`. -/
theorem hasDashDash_iff (s : String) : Api.hasDashDash s = true ↔ ∃ a b, s = a ++ "--" ++ b := by
  have h := (splits0 s.toList [] ⟨0⟩ []).2
  simp only [List.nil_append, String.ofList_toList, len8, List.length_nil, Nat.zero_add] at h
  have hs : s.splitOn "--" = String.splitOnAux s "--" ⟨0⟩ ⟨0⟩ ⟨0⟩ [] := by
    simp only [String.splitOn]
    rw [show (("--" : String) == "") = false by decide]
    rfl
  simp only [Api.hasDashDash, decide_eq_true_eq, hs, gt_iff_lt, h, dd_iff]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨String.ofList a, String.ofList b, ?_⟩
    apply String.toList_injective
    rw [h]
    simp
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.toList, b.toList, by simp⟩

end SvelteSSR.Pkg18SsrHydration01
