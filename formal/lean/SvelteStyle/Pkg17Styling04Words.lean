/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: the words of a value and the matchers of
  attribute selectors (TestAttribute, sec-attributemightmatch), stated without the functions of the
  model, and PossibleAttributeValues (sec-possibleattributevalues) against the values that a
  concatenation of chunks can have, word by word.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullCommand

namespace SvelteStyle.Pkg17Styling04

open SvelteStyle

/-! ## Words -/

/-- `x` is one of the strings between the white space of `s` (step 3 of TestAttribute,
    sec-attributemightmatch): it contains no white space, and it is preceded by white space or the
    start of `s`, and followed by white space or the end of `s`. -/
def IsWord (x s : List Char) : Prop :=
  ∃ a b, s = a ++ x ++ b ∧ (∀ c ∈ x, isWs c = false) ∧
    (a = [] ∨ ∃ a' c, a = a' ++ [c] ∧ isWs c = true) ∧ (b = [] ∨ ∃ c b', b = c :: b' ∧ isWs c = true)

/-- `IsWord` for strings (sec-attributemightmatch): `x` is a class of the class list `s`. -/
def Word (x s : String) : Prop := IsWord x.toList s.toList

/-- The words that are followed by white space when `v` is read after the ws-free text `t`
    (sec-attributemightmatch). -/
def doneW (t : List Char) : List Char → List (List Char)
  | [] => []
  | c :: v => if isWs c then t :: doneW [] v else doneW (t ++ [c]) v

/-- The text after the last white space when `v` is read after the ws-free text `t`
    (sec-attributemightmatch). -/
def lastW (t : List Char) : List Char → List Char
  | [] => t
  | c :: v => if isWs c then lastW [] v else lastW (t ++ [c]) v

theorem doneW_append (t u v : List Char) : doneW t (u ++ v) = doneW t u ++ doneW (lastW t u) v := by
  induction u generalizing t with
  | nil => simp [doneW, lastW]
  | cons c u ih => simp only [List.cons_append, doneW, lastW]; split <;> simp [ih]

theorem lastW_append (t u v : List Char) : lastW t (u ++ v) = lastW (lastW t u) v := by
  induction u generalizing t with
  | nil => simp [lastW]
  | cons c u ih => simp only [List.cons_append, lastW]; split <;> simp [ih]

theorem splitOnP_words (l t : List Char) :
    List.splitOnPPrepend isWs l t.reverse = doneW t l ++ [lastW t l] := by
  induction l generalizing t with
  | nil => simp [doneW, lastW]
  | cons c l ih =>
    cases h : isWs c
    · rw [List.splitOnPPrepend_cons_neg h]
      simpa [doneW, lastW, h] using ih (t ++ [c])
    · rw [List.splitOnPPrepend_cons_pos h]
      simpa [doneW, lastW, h] using ih []

theorem wsSplit_words (s : String) :
    wsSplit s = (doneW [] s.toList ++ [lastW [] s.toList]).map String.ofList := by
  rw [← splitOnP_words]
  simp only [wsSplit, List.reverse_nil, List.splitOnPPrepend_nil_right]
  exact String.toList_split_bool

theorem noWs_words (x t : List Char) (h : ∀ c ∈ x, isWs c = false) :
    doneW t x = [] ∧ lastW t x = t ++ x := by
  induction x generalizing t with
  | nil => simp [doneW, lastW]
  | cons c x ih =>
    have hc := h c (by simp)
    have := ih (t ++ [c]) (fun d hd => h d (by simp [hd]))
    simp [doneW, lastW, hc, this]

theorem words_split (x : List Char) : ∀ (v t : List Char), (∀ c ∈ t, isWs c = false) →
    x ∈ doneW t v ++ [lastW t v] → IsWord x (t ++ v) := by
  intro v
  induction v with
  | nil =>
    intro t ht h
    simp only [doneW, lastW, List.nil_append, List.mem_singleton] at h
    subst h
    exact ⟨[], [], by simp, ht, Or.inl rfl, Or.inl rfl⟩
  | cons c v ih =>
    intro t ht h
    cases hc : isWs c
    · simp only [doneW, lastW, hc, Bool.false_eq_true, ↓reduceIte] at h
      have := ih (t ++ [c]) (by
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact ht d hd
        · simp at hd; subst hd; exact hc) h
      simpa using this
    · simp only [doneW, lastW, hc, ↓reduceIte, List.cons_append, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨[], c :: v, by simp, ht, Or.inl rfl, Or.inr ⟨c, v, rfl, hc⟩⟩
      · obtain ⟨a, b, he, hx, ha, hb⟩ := ih [] (by simp) h
        simp only [List.nil_append] at he
        refine ⟨t ++ c :: a, b, by simp [he], hx, Or.inr ?_, hb⟩
        rcases ha with rfl | ⟨a', d, rfl, hd⟩
        · exact ⟨t, c, rfl, hc⟩
        · exact ⟨t ++ c :: a', d, by simp, hd⟩

theorem words_iff (x s : List Char) : x ∈ doneW [] s ++ [lastW [] s] ↔ IsWord x s := by
  constructor
  · intro h; simpa using words_split x s [] (by simp) h
  · rintro ⟨a, b, rfl, hx, ha, hb⟩
    have hl : lastW [] a = [] := by
      rcases ha with rfl | ⟨a', c, rfl, hc⟩
      · rfl
      · rw [lastW_append]; simp [lastW, hc]
    obtain ⟨h1, h2⟩ := noWs_words x [] hx
    simp only [List.append_assoc, doneW_append, lastW_append, hl, h1, h2, List.nil_append]
    rcases hb with rfl | ⟨c, b', rfl, hc⟩
    · simp [doneW, lastW]
    · simp [doneW, hc]

/-- **The strings obtained by splitting a value at white space are its words** (step 3 of
    TestAttribute, sec-attributemightmatch): `wsSplit`, which the analysis runs, is `Word`. -/
theorem mem_wsSplit (x s : String) : x ∈ wsSplit s ↔ Word x s := by
  rw [wsSplit_words, Word, ← words_iff, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩; simpa using hl
  · intro h; exact ⟨_, h, by simp⟩

/-! ## The matchers -/

/-- Whether the value `v` satisfies the matcher `m` with the expected value `e` (steps 2 to 5 of
    TestAttribute, sec-attributemightmatch, css.analysis.attribute). -/
def Holds (m : Matcher) (e v : String) : Prop :=
  match m with
  | .eq => v = e
  | .incl => Word e v
  | .dash => v = e ∨ ∃ t, v = e ++ "-" ++ t
  | .pre => ∃ t, v = e ++ t
  | .suf => ∃ t, v = t ++ e
  | .sub => ∃ t u, v = t ++ e ++ u

/-- The value that is compared (step 1 of TestAttribute, sec-attributemightmatch): in ASCII lowercase
    if the comparison is case-insensitive (css.analysis.attribute-case). -/
def folded (ci : Bool) (s : String) : String := if ci then lower s else s

theorem isPrefix_iff (p v : String) : isPrefix p v = true ↔ ∃ t, v = p ++ t := by
  simp only [isPrefix, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, h⟩; exact ⟨String.ofList t, by apply String.toList_injective; simp [h]⟩
  · rintro ⟨t, rfl⟩; exact ⟨t.toList, by simp⟩

theorem isSuffix_iff (p v : String) : isSuffix p v = true ↔ ∃ t, v = t ++ p := by
  simp only [isSuffix, List.isSuffixOf_iff_suffix]
  constructor
  · rintro ⟨t, h⟩; exact ⟨String.ofList t, by apply String.toList_injective; simp [h]⟩
  · rintro ⟨t, rfl⟩; exact ⟨t.toList, by simp⟩

theorem isInfix_iff (p v : String) : isInfix p v = true ↔ ∃ t u, v = t ++ p ++ u := by
  simp only [isInfix, List.any_eq_true, List.mem_range, isPrefix_iff]
  constructor
  · rintro ⟨i, _, t, h⟩
    refine ⟨String.ofList (v.toList.take i), t, ?_⟩
    apply String.toList_injective
    have h' := congrArg String.toList h
    simp only [String.toList_ofList, String.toList_append] at h'
    simp only [String.toList_append, String.toList_ofList, List.append_assoc, ← h', List.take_append_drop]
  · rintro ⟨t, u, rfl⟩
    refine ⟨t.length, by rw [String.length_append, String.length_append]; omega, u, ?_⟩
    apply String.toList_injective
    rw [← String.length_toList]
    simp

theorem dash_iff (e v : String) : isPrefix (e ++ "-") (v ++ "-") = true ↔ v = e ∨ ∃ t, v = e ++ "-" ++ t := by
  rw [isPrefix_iff]
  constructor
  · rintro ⟨t, h⟩
    have h' := congrArg String.toList h
    simp only [String.toList_append] at h'
    rcases List.eq_nil_or_concat t.toList with ht | ⟨l, c, ht⟩
    · left
      rw [ht, List.append_nil] at h'
      exact String.toList_injective (List.append_inj_left' h' rfl)
    · right
      refine ⟨String.ofList l, String.toList_injective ?_⟩
      rw [ht, List.concat_eq_append, ← List.append_assoc] at h'
      simpa using List.append_inj_left' h' rfl
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨"", by simp⟩
    · exact ⟨t ++ "-", by simp [String.append_assoc]⟩

/-- **TestAttribute** (sec-attributemightmatch) is `Holds` on the compared values
    (css.analysis.attribute, css.analysis.attribute-case), for every matcher and every value. -/
theorem testAttribute_iff (m : Matcher) (e : String) (ci : Bool) (v : String) :
    testAttribute m e ci v = true ↔ Holds m (folded ci e) (folded ci v) := by
  have : testAttribute m e ci v = testAttribute m (folded ci e) false (folded ci v) := by
    cases ci <;> rfl
  rw [this]
  cases m <;> simp only [testAttribute, Holds, Bool.false_eq_true, ↓reduceIte]
  · simp
  · simp [mem_wsSplit]
  · exact dash_iff _ _
  · exact isPrefix_iff _ _
  · exact isSuffix_iff _ _
  · exact isInfix_iff _ _

/-! ## PossibleAttributeValues, word by word -/

/-- The strings made of one possible value of each chunk (sec-possibleattributevalues). -/
def concats : List (List String) → List String
  | [] => [""]
  | c :: cs => c.flatMap fun v => (concats cs).map (v ++ ·)

/-- Step 2 of PossibleAttributeValues over the possible values of the chunks
    (sec-possibleattributevalues). -/
def pavRun : List (List String) → List String × List String → Option (List String × List String)
  | [], st => some st
  | c :: cs, (possible, prev) => (pavStep possible prev c).bind (pavRun cs)

/-- What the state of PossibleAttributeValues says about the strings `S` read so far
    (sec-possibleattributevalues). -/
structure Weak (S : List String) (poss prev : List String) : Prop where
  s1 : ∀ s ∈ S, ∀ x ∈ doneW [] s.toList, x ≠ [] →
    (∃ w ∈ poss, x ∈ doneW [] w.toList ++ [lastW [] w.toList]) ∨ ∃ p ∈ prev, x ∈ doneW [] p.toList
  s2 : ∀ s ∈ S, lastW [] s.toList ≠ [] → ∃ p ∈ prev, lastW [] p.toList = lastW [] s.toList
  e1 : ∀ w ∈ poss, ∀ x ∈ doneW [] w.toList ++ [lastW [] w.toList], x ≠ [] →
    ∃ s ∈ S, x ∈ doneW [] s.toList
  e2 : ∀ p ∈ prev, ∀ x ∈ doneW [] p.toList, x ≠ [] → ∃ s ∈ S, x ∈ doneW [] s.toList
  e3 : ∀ p ∈ prev, ∃ s ∈ S, lastW [] s.toList = lastW [] p.toList

/-- As `Weak`, and the state knows whether a new word can begin (sec-possibleattributevalues). -/
def Fresh (S : List String) (prev : List String) : Prop :=
  ∀ s ∈ S, lastW [] s.toList = [] → prev = [] ∨ ∃ p ∈ prev, lastW [] p.toList = []

theorem startsWs_words {v : String} (h : startsWs v = true) (t : List Char) :
    doneW t v.toList = t :: (doneW [] v.toList).tail ∧ lastW t v.toList = lastW [] v.toList := by
  unfold startsWs at h
  split at h
  · rename_i c l hv
    simp [hv, doneW, lastW, h]
  · simp at h

theorem endsWs_last {v : String} (h : endsWs v = true) (t : List Char) : lastW t v.toList = [] := by
  unfold endsWs at h
  split at h
  · rename_i c hv
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hv
    rw [hl, lastW_append]; simp [lastW, h]
  · simp at h

theorem mem_ext {S cur : List String} {z : String} :
    z ∈ S.flatMap (fun s => cur.map (s ++ ·)) ↔ ∃ s ∈ S, ∃ v ∈ cur, s ++ v = z := by
  simp [List.mem_flatMap]

/-- One step of PossibleAttributeValues (step 2 of sec-possibleattributevalues) keeps the words of
    the strings read so far. -/
theorem step_words {S poss prev cur poss' prev' : List String} (hw : Weak S poss prev)
    (hf : Fresh S prev) (hc : cur ≠ []) (hS : S ≠ [])
    (h : pavStep poss prev cur = some (poss', prev')) :
    Weak (S.flatMap fun s => cur.map (s ++ ·)) poss' prev' ∧
      Fresh (S.flatMap fun s => cur.map (s ++ ·)) prev' := by
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ hc
  obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ hS
  -- what happens at a white space value
  have hws : ∀ (t : List Char) v, startsWs v = true → ∀ x ≠ [], x ∈ doneW [] v.toList →
      x ∈ doneW t v.toList := by
    intro t v hv x hx hm
    rw [(startsWs_words hv t).1]
    rw [(startsWs_words hv []).1] at hm
    rcases List.mem_cons.mp hm with h | h
    · exact absurd h hx
    · exact List.mem_cons_of_mem _ h
  have hsub : ∀ (t : List Char) v, startsWs v = true → ∀ x ≠ [], x ∈ doneW t v.toList →
      x = t ∨ x ∈ doneW [] v.toList := by
    intro t v hv x _ hm
    rw [(startsWs_words hv t).1] at hm
    rcases List.mem_cons.mp hm with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  unfold pavStep at h
  simp only at h
  split at h
  · -- step 2.b.ii
    rename_i hbr
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at hbr
    obtain ⟨hprev, hrest⟩ := hbr
    obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hrest
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    -- the members of the new state
    have mposs : ∀ w, w ∈ poss → w ∈ (if (cur.filter startsWs).isEmpty = true then poss else poss ++ prev) ++
        (cur.filter startsWs).filter endsWs := by
      intro w hw'; split <;> simp [hw']
    have mprev : ∀ v ∈ cur, startsWs v = true → ∀ p ∈ prev,
        p ∈ (if (cur.filter startsWs).isEmpty = true then poss else poss ++ prev) ++
          (cur.filter startsWs).filter endsWs := by
      intro v hv hvs p hp
      have : (cur.filter startsWs).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨v, by simp [hv, hvs]⟩
      simp [this, hp]
    have hsp : lastW [] (" " : String).toList = [] ∧ doneW [] (" " : String).toList = [[]] := by decide
    generalize hq0 : prev.flatMap (fun p => (cur.filter (!startsWs ·)).map (p ++ ·)) ++
      (cur.filter startsWs).filter (!endsWs ·) = q0
    generalize hq1 : (if (cur.filter startsWs).any endsWs = true then q0 ++ [" "] else q0) = q1
    have mq : ∀ p ∈ q0, p ∈ q1 := by
      intro p hp; subst hq1; split <;> simp [hp]
    have mof : ∀ p ∈ q1, p ∈ q0 ∨ (p = " " ∧ ∃ v ∈ cur, startsWs v = true ∧ endsWs v = true) := by
      intro p hp; subst hq1
      split at hp
      · rename_i hany
        rcases List.mem_append.mp hp with hp | hp
        · exact Or.inl hp
        · obtain ⟨v, hv, hve⟩ := List.any_eq_true.mp hany
          simp only [List.mem_filter] at hv
          exact Or.inr ⟨by simpa using hp, v, hv.1, hv.2, hve⟩
      · exact Or.inl hp
    have mcat : ∀ p ∈ prev, ∀ v ∈ cur, startsWs v = false → p ++ v ∈ q1 := by
      intro p hp v hv hvs
      refine mq _ ?_
      subst hq0
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨v, ?_, rfl⟩⟩)
      simp [hv, hvs]
    have mws : ∀ v ∈ cur, startsWs v = true → endsWs v = false → v ∈ q1 := by
      intro v hv hvs hve
      refine mq _ ?_
      subst hq0
      exact List.mem_append_right _ (by simp [hv, hvs, hve])
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hr0
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro z hz x hx hne
      obtain ⟨s, hs, v, hv, rfl⟩ := mem_ext.mp hz
      rw [String.toList_append, doneW_append, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases hw.s1 s hs x hx hne with ⟨w, hw1, hw2⟩ | ⟨p, hp, hp2⟩
        · exact Or.inl ⟨w, mposs w hw1, hw2⟩
        · refine Or.inr ⟨p ++ r0, mcat p hp r0 hr0.1 hr0.2, ?_⟩
          rw [String.toList_append, doneW_append]; exact List.mem_append_left _ hp2
      · cases hvs : startsWs v
        · have : ∃ p ∈ prev, lastW [] p.toList = lastW [] s.toList := by
            by_cases ht : lastW [] s.toList = []
            · rcases hf s hs ht with h | ⟨p, hp, h⟩
              · exact absurd h hprev
              · exact ⟨p, hp, by rw [h, ht]⟩
            · exact hw.s2 s hs ht
          obtain ⟨p, hp, hpt⟩ := this
          refine Or.inr ⟨p ++ v, mcat p hp v hv hvs, ?_⟩
          rw [String.toList_append, doneW_append, hpt]; exact List.mem_append_right _ hx
        · rcases hsub _ v hvs x hne hx with rfl | hx
          · obtain ⟨p, hp, hpt⟩ := hw.s2 s hs hne
            exact Or.inl ⟨p, mprev v hv hvs p hp, by simp [hpt]⟩
          · cases hve : endsWs v
            · exact Or.inr ⟨v, mws v hv hvs hve, hx⟩
            · exact Or.inl ⟨v, by simp [hv, hvs, hve], List.mem_append_left _ hx⟩
    · intro z hz hne
      obtain ⟨s, hs, v, hv, rfl⟩ := mem_ext.mp hz
      rw [String.toList_append, lastW_append] at hne ⊢
      cases hvs : startsWs v
      · have : ∃ p ∈ prev, lastW [] p.toList = lastW [] s.toList := by
          by_cases ht : lastW [] s.toList = []
          · rcases hf s hs ht with h | ⟨p, hp, h⟩
            · exact absurd h hprev
            · exact ⟨p, hp, by rw [h, ht]⟩
          · exact hw.s2 s hs ht
        obtain ⟨p, hp, hpt⟩ := this
        exact ⟨p ++ v, mcat p hp v hv hvs, by rw [String.toList_append, lastW_append, hpt]⟩
      · have hve : endsWs v = false := by
          cases hve : endsWs v
          · rfl
          · exact absurd (endsWs_last hve _) hne
        exact ⟨v, mws v hv hvs hve, ((startsWs_words hvs _).2).symm⟩
    · intro w hw' x hx hne
      rw [List.mem_append] at hw'
      have hold : w ∈ poss ∨ (w ∈ prev ∧ ∃ v ∈ cur, startsWs v = true) ∨
          (w ∈ cur ∧ startsWs w = true ∧ endsWs w = true) := by
        rcases hw' with h | h
        · split at h
          · exact Or.inl h
          · rename_i hnil
            rw [Bool.not_eq_true, List.isEmpty_eq_false_iff_exists_mem] at hnil
            obtain ⟨v, hv⟩ := hnil
            simp only [List.mem_filter] at hv
            rcases List.mem_append.mp h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h, v, hv⟩)
        · simp only [List.mem_filter] at h
          exact Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)
      rcases hold with h | ⟨hp, v, hv, hvs⟩ | ⟨hv, hvs, hve⟩
      · obtain ⟨s, hs, hx'⟩ := hw.e1 w h x hx hne
        exact ⟨s ++ v0, mem_ext.mpr ⟨s, hs, v0, hv0, rfl⟩, by
          rw [String.toList_append, doneW_append]; exact List.mem_append_left _ hx'⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨s, hs, hx'⟩ := hw.e2 w hp x hx hne
          exact ⟨s ++ v0, mem_ext.mpr ⟨s, hs, v0, hv0, rfl⟩, by
            rw [String.toList_append, doneW_append]; exact List.mem_append_left _ hx'⟩
        · simp only [List.mem_singleton] at hx
          obtain ⟨s, hs, hst⟩ := hw.e3 w hp
          exact ⟨s ++ v, mem_ext.mpr ⟨s, hs, v, hv, rfl⟩, by
            rw [String.toList_append, doneW_append, (startsWs_words hvs _).1, hst, hx]; simp⟩
      · rw [endsWs_last hve, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact ⟨s0 ++ w, mem_ext.mpr ⟨s0, hs0, w, hv, rfl⟩, by
            rw [String.toList_append, doneW_append]
            exact List.mem_append_right _ (hws _ w hvs x hne hx)⟩
        · exact absurd hx hne
    · intro p hp x hx hne
      rcases mof p hp with hp | ⟨rfl, _⟩
      rotate_left
      · rw [hsp.2] at hx; simp at hx; exact absurd hx hne
      subst hq0
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        simp only [List.mem_filter] at hv
        rw [String.toList_append, doneW_append, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨s, hs, hx'⟩ := hw.e2 q hq x hx hne
          exact ⟨s ++ v, mem_ext.mpr ⟨s, hs, v, hv.1, rfl⟩, by
            rw [String.toList_append, doneW_append]; exact List.mem_append_left _ hx'⟩
        · obtain ⟨s, hs, hst⟩ := hw.e3 q hq
          exact ⟨s ++ v, mem_ext.mpr ⟨s, hs, v, hv.1, rfl⟩, by
            rw [String.toList_append, doneW_append, hst]; exact List.mem_append_right _ hx⟩
      · simp only [List.mem_filter] at hp
        exact ⟨s0 ++ p, mem_ext.mpr ⟨s0, hs0, p, hp.1.1, rfl⟩, by
          rw [String.toList_append, doneW_append]
          exact List.mem_append_right _ (hws _ p hp.1.2 x hne hx)⟩
    · intro p hp
      rcases mof p hp with hp | ⟨rfl, v, hv, _, hve⟩
      rotate_left
      · exact ⟨s0 ++ v, mem_ext.mpr ⟨s0, hs0, v, hv, rfl⟩, by
          rw [String.toList_append, lastW_append, endsWs_last hve, hsp.1]⟩
      subst hq0
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        simp only [List.mem_filter] at hv
        obtain ⟨s, hs, hst⟩ := hw.e3 q hq
        exact ⟨s ++ v, mem_ext.mpr ⟨s, hs, v, hv.1, rfl⟩, by
          rw [String.toList_append, String.toList_append, lastW_append, lastW_append, hst]⟩
      · simp only [List.mem_filter] at hp
        exact ⟨s0 ++ p, mem_ext.mpr ⟨s0, hs0, p, hp.1.1, rfl⟩, by
          rw [String.toList_append, lastW_append, (startsWs_words hp.1.2 _).2]⟩
    · intro z hz ht
      obtain ⟨s, hs, v, hv, rfl⟩ := mem_ext.mp hz
      right
      rw [String.toList_append, lastW_append] at ht
      cases hvs : startsWs v
      · have hp : ∃ p ∈ prev, lastW [] p.toList = lastW [] s.toList := by
          by_cases ht : lastW [] s.toList = []
          · rcases hf s hs ht with h | ⟨p, hp, h⟩
            · exact absurd h hprev
            · exact ⟨p, hp, by rw [h, ht]⟩
          · exact hw.s2 s hs ht
        obtain ⟨p, hp, hpt⟩ := hp
        exact ⟨p ++ v, mcat p hp v hv hvs, by rw [String.toList_append, lastW_append, hpt, ht]⟩
      · cases hve : endsWs v
        · exact ⟨v, mws v hv hvs hve, by rw [← (startsWs_words hvs (lastW [] s.toList)).2, ht]⟩
        · refine ⟨" ", ?_, hsp.1⟩
          have hany : (cur.filter startsWs).any endsWs = true :=
            List.any_eq_true.mpr ⟨v, by simp [hv, hvs], hve⟩
          subst hq1; simp [hany]
  · -- steps 2.b.iii to 2.e
    rename_i hbr
    have hbr' : prev = [] ∨ ∀ v ∈ cur, startsWs v = true := by
      by_cases hp : prev = []
      · exact Or.inl hp
      · right
        intro v hv
        cases hvs : startsWs v
        · exfalso; apply hbr
          have : (cur.filter (!startsWs ·)).isEmpty = false := by
            rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨v, by simp [hv, hvs]⟩
          simp [this, hp]
        · rfl
    -- reading a value after `s` is like reading it at the start
    have hdone : ∀ s ∈ S, ∀ v ∈ cur, ∀ x ≠ [], x ∈ doneW [] v.toList → x ∈ doneW (lastW [] s.toList) v.toList := by
      intro s hs v hv x hne hx
      rcases hbr' with h | h
      · have : lastW [] s.toList = [] := by
          by_cases ht : lastW [] s.toList = []
          · exact ht
          · obtain ⟨p, hp, _⟩ := hw.s2 s hs ht; simp [h] at hp
        rw [this]; exact hx
      · exact hws _ v (h v hv) x hne hx
    have hlast : ∀ s ∈ S, ∀ v ∈ cur, lastW (lastW [] s.toList) v.toList = lastW [] v.toList := by
      intro s hs v hv
      rcases hbr' with h | h
      · have : lastW [] s.toList = [] := by
          by_cases ht : lastW [] s.toList = []
          · exact ht
          · obtain ⟨p, hp, _⟩ := hw.s2 s hs ht; simp [h] at hp
        rw [this]
      · exact (startsWs_words (h v hv) _).2
    have hinv : ∀ s ∈ S, ∀ v ∈ cur, ∀ x ≠ [], x ∈ doneW (lastW [] s.toList) v.toList →
        x ∈ doneW [] v.toList ∨ ∃ p ∈ prev, lastW [] p.toList = x := by
      intro s hs v hv x hne hx
      rcases hbr' with h | h
      · have : lastW [] s.toList = [] := by
          by_cases ht : lastW [] s.toList = []
          · exact ht
          · obtain ⟨p, hp, _⟩ := hw.s2 s hs ht; simp [h] at hp
        rw [this] at hx; exact Or.inl hx
      · rcases hsub _ v (h v hv) x hne hx with rfl | hx
        · exact Or.inr (hw.s2 s hs hne)
        · exact Or.inl hx
    have hsp : lastW [] (" " : String).toList = [] ∧ doneW [] (" " : String).toList = [[]] := by decide
    -- the new state
    have hst : ∃ pr1, poss' = (poss ++ prev) ++ cur.filter endsWs ∧
        prev' = pr1 ∧ pr1 = (if (cur.filter (!endsWs ·)).length < cur.length
          then cur.filter (!endsWs ·) ++ [" "] else cur.filter (!endsWs ·)) := by
      have key : ∀ (l : List String) (q : List String),
          (if q.length > 20 then none else some (l ++ cur.filter endsWs, q)) = some (poss', prev') →
          poss' = l ++ cur.filter endsWs ∧ prev' = q := by
        intro l q h
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
      by_cases hp : prev = []
      · subst hp
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append] at h
        obtain ⟨h1, h2⟩ := key _ _ h
        exact ⟨_, by simpa using h1, h2, rfl⟩
      · have hpe : prev.isEmpty = false := by simpa using hp
        simp only [hpe, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
        obtain ⟨h1, h2⟩ := key _ _ h
        exact ⟨_, h1, h2, rfl⟩
    obtain ⟨pr1, rfl, rfl, hpr⟩ := hst
    have mnew : ∀ v ∈ cur, endsWs v = false → v ∈ prev' := by
      intro v hv hve; rw [hpr]; split <;> simp [hv, hve]
    have mof : ∀ p ∈ prev', (p ∈ cur ∧ endsWs p = false) ∨ (p = " " ∧ ∃ v ∈ cur, endsWs v = true) := by
      intro p hp
      rw [hpr] at hp
      split at hp
      · rename_i hlt
        rcases List.mem_append.mp hp with hp | hp
        · left; simpa using hp
        · right
          refine ⟨by simpa using hp, ?_⟩
          rcases Classical.em (∃ v ∈ cur, endsWs v = true) with h | h
          · exact h
          · exfalso
            have : cur.filter (!endsWs ·) = cur := by
              rw [List.filter_eq_self]
              intro v hv
              cases hve : endsWs v
              · rfl
              · exact absurd ⟨v, hv, hve⟩ h
            rw [this] at hlt; omega
      · left; simpa using hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro z hz x hx hne
      obtain ⟨s, hs, v, hv, rfl⟩ := mem_ext.mp hz
      rw [String.toList_append, doneW_append, List.mem_append] at hx
      rcases hx with hx | hx
      · left
        rcases hw.s1 s hs x hx hne with ⟨w, hw1, hw2⟩ | ⟨p, hp, hp2⟩
        · exact ⟨w, by simp [hw1], hw2⟩
        · exact ⟨p, by simp [hp], List.mem_append_left _ hp2⟩
      · rcases hinv s hs v hv x hne hx with hx | ⟨p, hp, hpx⟩
        · cases hve : endsWs v
          · exact Or.inr ⟨v, mnew v hv hve, hx⟩
          · exact Or.inl ⟨v, by simp [hv, hve], List.mem_append_left _ hx⟩
        · exact Or.inl ⟨p, by simp [hp], by simp [hpx]⟩
    · intro z hz hne
      obtain ⟨s, hs, v, hv, rfl⟩ := mem_ext.mp hz
      rw [String.toList_append, lastW_append, hlast s hs v hv] at hne ⊢
      have hve : endsWs v = false := by
        cases hve : endsWs v
        · rfl
        · exact absurd (endsWs_last hve _) hne
      exact ⟨v, mnew v hv hve, rfl⟩
    · intro w hw' x hx hne
      rcases List.mem_append.mp hw' with hw' | hw'
      · rcases List.mem_append.mp hw' with hw' | hp
        · obtain ⟨s, hs, hx'⟩ := hw.e1 w hw' x hx hne
          exact ⟨s ++ v0, mem_ext.mpr ⟨s, hs, v0, hv0, rfl⟩, by
            rw [String.toList_append, doneW_append]; exact List.mem_append_left _ hx'⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨s, hs, hx'⟩ := hw.e2 w hp x hx hne
            exact ⟨s ++ v0, mem_ext.mpr ⟨s, hs, v0, hv0, rfl⟩, by
              rw [String.toList_append, doneW_append]; exact List.mem_append_left _ hx'⟩
          · simp only [List.mem_singleton] at hx
            obtain ⟨s, hs, hst⟩ := hw.e3 w hp
            have hvs : startsWs v0 = true := by
              rcases hbr' with h | h
              · simp [h] at hp
              · exact h v0 hv0
            exact ⟨s ++ v0, mem_ext.mpr ⟨s, hs, v0, hv0, rfl⟩, by
              rw [String.toList_append, doneW_append, (startsWs_words hvs _).1, hst, hx]; simp⟩
      · simp only [List.mem_filter] at hw'
        rw [endsWs_last hw'.2, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact ⟨s0 ++ w, mem_ext.mpr ⟨s0, hs0, w, hw'.1, rfl⟩, by
            rw [String.toList_append, doneW_append]
            exact List.mem_append_right _ (hdone s0 hs0 w hw'.1 x hne hx)⟩
        · exact absurd hx hne
    · intro p hp x hx hne
      rcases mof p hp with ⟨hp, _⟩ | ⟨rfl, _⟩
      · exact ⟨s0 ++ p, mem_ext.mpr ⟨s0, hs0, p, hp, rfl⟩, by
          rw [String.toList_append, doneW_append]
          exact List.mem_append_right _ (hdone s0 hs0 p hp x hne hx)⟩
      · rw [hsp.2] at hx; simp at hx; exact absurd hx hne
    · intro p hp
      rcases mof p hp with ⟨hp, _⟩ | ⟨rfl, v, hv, hve⟩
      · exact ⟨s0 ++ p, mem_ext.mpr ⟨s0, hs0, p, hp, rfl⟩, by
          rw [String.toList_append, lastW_append, hlast s0 hs0 p hp]⟩
      · exact ⟨s0 ++ v, mem_ext.mpr ⟨s0, hs0, v, hv, rfl⟩, by
          rw [String.toList_append, lastW_append, endsWs_last hve, hsp.1]⟩
    · intro z hz ht
      obtain ⟨s, hs, v, hv, rfl⟩ := mem_ext.mp hz
      right
      rw [String.toList_append, lastW_append, hlast s hs v hv] at ht
      cases hve : endsWs v
      · exact ⟨v, mnew v hv hve, ht⟩
      · refine ⟨" ", ?_, hsp.1⟩
        have hlt : (cur.filter (!endsWs ·)).length < cur.length := by
          rcases Nat.lt_or_ge (cur.filter (!endsWs ·)).length cur.length with h | h
          · exact h
          · exfalso
            have := List.length_filter_eq_length_iff.mp (Nat.le_antisymm (List.length_filter_le _ _) h) v hv
            simp [hve] at this
        rw [hpr]; simp [hlt]

theorem concats_append_step (S : List String) (c : List String) (cs : List (List String)) :
    ((S.flatMap fun s => c.map (s ++ ·)).flatMap fun s => (concats cs).map (s ++ ·)) =
      S.flatMap fun s => (concats (c :: cs)).map (s ++ ·) := by
  simp only [concats, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1; funext s; congr 1; funext v; congr 1; funext w; simp [String.append_assoc]

theorem run_words : ∀ (cs : List (List String)) (S poss prev poss' prev' : List String),
    Weak S poss prev → Fresh S prev → S ≠ [] → (∀ c ∈ cs, c ≠ []) →
    pavRun cs (poss, prev) = some (poss', prev') →
    Weak (S.flatMap fun s => (concats cs).map (s ++ ·)) poss' prev' := by
  intro cs
  induction cs with
  | nil =>
    intro S poss prev poss' prev' hw _ _ _ h
    simp only [pavRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [concats] using hw
  | cons c cs ih =>
    intro S poss prev poss' prev' hw hf hS hne h
    simp only [pavRun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, r1⟩, h1, h2⟩ := h
    obtain ⟨hw1, hf1⟩ := step_words hw hf (hne c (by simp)) hS h1
    have hS1 : (S.flatMap fun s => c.map (s ++ ·)) ≠ [] := by
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ (hne c (by simp))
      obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ hS
      exact List.ne_nil_of_mem (mem_ext.mpr ⟨s0, hs0, v0, hv0, rfl⟩)
    rw [← concats_append_step]
    exact ih _ _ _ _ _ hw1 hf1 hS1 (fun c hc => hne c (by simp [hc])) h2

/-- PossibleAttributeValues is `pavRun` on the possible values of the chunks
    (sec-possibleattributevalues). -/
theorem possibleValues_run (lits : List (String × JsPrim)) (isClass : Bool) (cs : List Chunk)
    (vals : List (List String)) (hv : cs.map (chunkValuesFixWith lits isClass) = vals.map some) :
    possibleValuesFixWith lits isClass cs = (pavRun vals ([], [])).map fun st => st.1 ++ st.2 := by
  have : ∀ (cs : List Chunk) (vals : List (List String)) (st : Option (List String × List String)),
      cs.map (chunkValuesFixWith lits isClass) = vals.map some →
      cs.foldl (fun (acc : Option (List String × List String)) k =>
        match acc, chunkValuesFixWith lits isClass k with
        | some (possible, prev), some cur => pavStep possible prev cur
        | _, _ => none) st = st.bind (pavRun vals) := by
    intro cs
    induction cs with
    | nil =>
      intro vals st h
      cases vals with
      | nil => cases st <;> simp [pavRun]
      | cons _ _ => simp at h
    | cons k cs ih =>
      intro vals st h
      cases vals with
      | nil => simp at h
      | cons c vals =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [List.foldl_cons, ih vals _ h.2, h.1]
        cases st with
        | none => rfl
        | some st => rfl
  exact congrArg (Option.map fun st => st.1 ++ st.2) (this cs vals (some ([], [])) hv)

/-- **The possible values have the words of the value** (css.analysis.class-dynamic, NOTE of
    sec-possibleattributevalues): let `vals` be the possible values of the chunks, and `vs` the result
    of PossibleAttributeValues. A nonempty string is a word of some possible value exactly when it is a
    word of a string made of one possible value of each chunk. The space of step 2.b.ii.3 is
    needed for this: svelte 5.59.2 does not append it and misses words (`space_needed`,
    sec-annex-f-css-possible-values-space). -/
theorem possible_words (lits : List (String × JsPrim)) (isClass : Bool) (cs : List Chunk)
    (vals : List (List String)) (hv : cs.map (chunkValuesFixWith lits isClass) = vals.map some)
    (hne : ∀ c ∈ vals, c ≠ []) (vs : List String)
    (h : possibleValuesFixWith lits isClass cs = some vs) (x : String) (hx : x ≠ "") :
    (∃ w ∈ vs, Word x w) ↔ ∃ s ∈ concats vals, Word x s := by
  have hx' : x.toList ≠ [] := by simpa using hx
  rw [possibleValues_run lits isClass cs vals hv] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨poss, prev⟩, hr, rfl⟩ := h
  have h0 : Weak [""] [] [] := by
    constructor <;> simp [doneW, lastW]
  have hw := run_words vals [""] [] [] poss prev h0 (by simp [Fresh]) (by simp) hne hr
  have hS : (([""] : List String).flatMap fun s => (concats vals).map (s ++ ·)) = concats vals := by simp
  rw [hS] at hw
  simp only [Word, ← words_iff]
  constructor
  · rintro ⟨w, hwm, hwx⟩
    rcases List.mem_append.mp hwm with hwm | hwm
    · obtain ⟨s, hs, hs'⟩ := hw.e1 w hwm _ hwx hx'
      exact ⟨s, hs, List.mem_append_left _ hs'⟩
    · rcases List.mem_append.mp hwx with hwx | hwx
      · obtain ⟨s, hs, hs'⟩ := hw.e2 w hwm _ hwx hx'
        exact ⟨s, hs, List.mem_append_left _ hs'⟩
      · obtain ⟨s, hs, hs'⟩ := hw.e3 w hwm
        rw [List.mem_singleton] at hwx
        exact ⟨s, hs, by simp [hs', hwx]⟩
  · rintro ⟨s, hs, hsx⟩
    rcases List.mem_append.mp hsx with hsx | hsx
    · rcases hw.s1 s hs _ hsx hx' with ⟨w, hwm, h⟩ | ⟨p, hp, h⟩
      · exact ⟨w, List.mem_append_left _ hwm, h⟩
      · exact ⟨p, List.mem_append_right _ hp, List.mem_append_left _ h⟩
    · rw [List.mem_singleton] at hsx
      obtain ⟨p, hp, h⟩ := hw.s2 s hs (by rw [← hsx]; exact hx')
      exact ⟨p, List.mem_append_right _ hp, by simp [h, hsx]⟩

/-- **The space of step 2.b.ii.3** (sec-possibleattributevalues): `class="a{u ? 'b' : ' '}c"`, whose value
    can be `a c`, has a possible value with the word `c`. Without the space that the step appends to
    `prev`, the last chunk gives only `abc`; svelte 5.59.2 reports `.c` as unused and removes it
    (sec-annex-f-css-possible-values-space). -/
theorem space_needed :
    let cs : List Chunk := [.text "a", .expr (.cond (.lit "b") (.lit " ")) "", .text "c"]
    ∃ vs, possibleValuesFixWith [] true cs = some vs ∧ "a c" ∈ concats [["a"], ["b", " "], ["c"]] ∧
      Word "c" "a c" ∧ ∃ w ∈ vs, Word "c" w := by
  refine ⟨["a", " ", "abc", " c"], ?_, by decide +kernel, ?_, ?_⟩
  · rw [possibleValues_run [] true _ [["a"], ["b", " "], ["c"]] (by
      simp [chunkValuesFixWith, gatherFixWith, gatherStr, GExpr.toJWith, gatherJ, unionJ, JsPrim.toStr]
      decide)]
    decide +kernel
  · rw [Word, ← words_iff]; decide +kernel
  · simp only [Word, ← words_iff]; decide +kernel

end SvelteStyle.Pkg17Styling04
