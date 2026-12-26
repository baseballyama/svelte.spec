/-
  Annex D.4 (SvelteSyntax), work package 03-scoping-08: which `script` start tag decides [TS]
  (ts.lang, ts.lang-any-script, ts.no-lang; sec-istypescriptsource).

  `Pkg00Front03.isTs` is IsTypeScriptSource: the regular expression R, tried from left to right. This file
  proves what it computes on the shapes that the requirements speak about, for source texts of any length:

  - `LangTag z v`: `z` is the text between `<script` and the `>` of a start tag with one attribute
    `lang` with the value `v`, quoted or not, before and after any other attributes;
  - `Silent p`: a text in which no `script` start tag outside HTML comments has a `lang` attribute;
  - `first_lang_decides`: after such a text, the tag decides, whatever follows it: [TS] is true if and only if
    `v` is `ts`. `no_lang_false`: without such a tag [TS] is false.
-/
import SvelteSyntax.Pkg00Front03Ts

namespace SvelteSyntax.Pkg03Scoping08

open SvelteSyntax SvelteCore Pkg00Front01 Pkg00Front03

/-! ## Texts of start tags -/

/-- A quotation mark of an attribute value (sec-script-element). -/
def IsQuote (q : Nat) : Prop := q = 34 ∨ q = 39

instance (q : Nat) : Decidable (IsQuote q) := by unfold IsQuote; exact inferInstance

/-- Every quoted value that begins after a `=` of the text ends in the text (sec-script-element). The text of
    a start tag satisfies it, whatever its values contain, unless a value itself contains `=` followed by
    a quotation mark. -/
def Closed (z : List Nat) : Prop :=
  ∀ l q t, IsQuote q → z = l ++ 61 :: q :: t → ∃ v r, t = v ++ q :: r ∧ q ∉ v

/-- The text does not contain `lang=` (sec-istypescriptsource): no attribute whose name ends in `lang` has a
    value there. -/
def NoLang (z : List Nat) : Prop := ∀ l t, z ≠ l ++ langOpen ++ t

theorem Closed.right {u x : List Nat} (h : Closed (u ++ x)) : Closed x := by
  intro l q t hq e
  exact h (u ++ l) q t hq (by rw [e]; simp)

/-- What remains after a part without `>` still contains the end of the start tag. -/
theorem tail_split {x u r rest : List Nat} (hu : 62 ∉ u) (h : x ++ 62 :: rest = u ++ r) :
    ∃ x', x = u ++ x' ∧ r = x' ++ 62 :: rest := by
  rcases List.append_eq_append_iff.mp h with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
  · cases k with
    | nil => exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons c k =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h1, ← h2.1]; simp) hu
  · exact ⟨k, h1, h2⟩

section
variable {rest : List Nat}

/-- A quoted value after a `=` of the start tag ends in it (sec-istypescriptsource). -/
theorem quoted_in {l t r : List Nat} {p : Nat} (hp : IsQuote p) (hz : Closed (l ++ 61 :: t))
    (h : r ∈ quotedValue p (t ++ 62 :: rest)) : ∃ m x, t = m ++ x ∧ r = x ++ 62 :: rest := by
  obtain ⟨s, h1, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, h2, h⟩ := List.mem_flatMap.mp h
  rw [eat_mem] at h1 h
  obtain ⟨w, h3, hw⟩ := many_mem.mp h2
  subst h h3
  have hp62 : p ≠ 62 := by rcases hp with rfl | rfl <;> decide
  cases t with
  | nil => simp at h1; exact absurd h1.1.symm hp62
  | cons c t =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨v, r', rfl, hv⟩ := hz l c t hp rfl
    have hcw : c ∉ w := fun hm => by simpa using hw c hm
    have := split_at (x := r' ++ 62 :: rest) (y := r) hv hcw (by simpa using h1)
    exact ⟨c :: v ++ [c], r', by simp, this.2.symm⟩

/-- One attribute with a value, as R reads it from any place in a start tag, ends in the start tag
    (sec-istypescriptsource). -/
theorem tsAttr_in {x r : List Nat} (hz : Closed x) (h : r ∈ tsAttr (x ++ 62 :: rest)) :
    ∃ m x', x = m ++ x' ∧ r = x' ++ 62 :: rest := by
  obtain ⟨s, h1, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, h2, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, h3, h⟩ := List.mem_flatMap.mp h
  rw [eat_mem] at h2
  subst h2
  obtain ⟨d, u, h4, hd, hu⟩ := many1_mem.mp h1
  have hn : 62 ∉ d :: u := by
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simp at hd
    · simpa using hu 62 hm
  obtain ⟨x1, rfl, h5⟩ := tail_split hn h4
  cases x1 with
  | nil => simp at h5
  | cons c t' =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    have hval : ∃ m x2, t' = m ++ x2 ∧ y = x2 ++ 62 :: rest := by
      simp only [List.mem_append] at h3
      rcases h3 with (h3 | h3) | h3
      · exact quoted_in (.inl rfl) hz h3
      · exact quoted_in (.inr rfl) hz h3
      · obtain ⟨a, b, h6, ha, hb⟩ := many1_mem.mp h3
        have : 62 ∉ a :: b := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hm
          · simp at ha
          · simpa using hb 62 hm
        obtain ⟨x2, h7, h8⟩ := tail_split this h6
        exact ⟨_, x2, h7, h8⟩
    obtain ⟨m, x2, rfl, rfl⟩ := hval
    obtain ⟨a, b, h6, ha, hb⟩ := many1_mem.mp h
    have : 62 ∉ a :: b := by
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact absurd ha (by decide)
      · exact absurd (hb 62 hm) (by decide)
    obtain ⟨x3, rfl, h8⟩ := tail_split this h6
    exact ⟨d :: u ++ 61 :: (m ++ a :: b), x3, by simp, h8⟩

theorem tsAttrs_in : ∀ {n : Nat} {x r : List Nat}, Closed x → r ∈ tsAttrs n (x ++ 62 :: rest) →
    ∃ m x', x = m ++ x' ∧ r = x' ++ 62 :: rest
  | 0, x, r, _, h => ⟨[], x, rfl, by simpa [tsAttrs] using h⟩
  | n + 1, x, r, hz, h => by
    simp only [tsAttrs, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨s, h1, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨m, x', rfl, rfl⟩ := tsAttr_in hz h1
      obtain ⟨m', x'', rfl, rfl⟩ := tsAttrs_in hz.right h2
      exact ⟨m ++ m', x'', by simp, rfl⟩
    · exact ⟨[], x, rfl, h⟩

/-- Every place at which R looks for `lang=` lies in the start tag (sec-istypescriptsource). -/
theorem place_in {n : Nat} {x r : List Nat} (hz : Closed x)
    (h : r ∈ many (· != 62) (x ++ 62 :: rest) ++ tsAttrs n (x ++ 62 :: rest)) :
    ∃ m x', x = m ++ x' ∧ r = x' ++ 62 :: rest := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨u, h1, hu⟩ := many_mem.mp h
    obtain ⟨x', h2, h3⟩ := tail_split (fun hm => by simpa using hu 62 hm) h1
    exact ⟨u, x', h2, h3⟩
  · exact tsAttrs_in hz h

/-! ## A tag without a `lang` attribute -/

/-- What the second alternative of R reads in a start tag that begins at `<script` (sec-istypescriptsource): the
    texts after a `lang=` of the start tag. -/
theorem tsScript_parts {z : List Nat} (hz : Closed z) {s2 s3 t : List Nat} (h2 : s2 ∈ many1 Pkg00Front03.isWs (z ++ 62 :: rest))
    (h3 : s3 ∈ many (· != 62) s2 ++ tsAttrs s2.length s2) (h4 : s3 = langOpen ++ t) :
    ∃ l t', z = l ++ langOpen ++ t' ∧ t = t' ++ 62 :: rest := by
  obtain ⟨d, w, h5, hd, hw⟩ := many1_mem.mp h2
  have : 62 ∉ d :: w := by
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd hd (by decide)
    · exact absurd (hw 62 hm) (by decide)
  obtain ⟨x, rfl, rfl⟩ := tail_split this h5
  obtain ⟨m, x', rfl, rfl⟩ := place_in hz.right h3
  obtain ⟨t', rfl, rfl⟩ := tail_split (show 62 ∉ langOpen by decide) h4
  exact ⟨d :: w ++ m, t', by simp, rfl⟩

/-- **A `script` start tag without a `lang` attribute does not match R** (sec-istypescriptsource,
    ts.lang-any-script): it decides nothing, whatever follows it. -/
theorem no_lang_script {z : List Nat} (hz : Closed z) (hn : NoLang z) :
    tsScript (scriptOpen ++ z ++ 62 :: rest) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun v h => ?_
  obtain ⟨s1, h1, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s2, h2, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s3, h3, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, h4, -⟩ := List.mem_flatMap.mp h
  rw [eat_mem, List.append_assoc] at h1
  rw [eat_mem] at h4
  obtain rfl := List.append_cancel_left h1
  obtain ⟨l, t', h5, -⟩ := tsScript_parts hz h2 h3 h4
  exact hn l t' h5

/-! ## The tag that decides -/

/-- A code point of the value of `lang` that R can capture (sec-istypescriptsource). -/
def ValueChar (c : Nat) : Prop := c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 32 ∧ c ≠ 62

/-- `y`, the text after `lang=`, begins with the value `v` (ts.lang): `"v"`, `'v'`, or `v` alone, which U+0020 or the
    end of the start tag follows. -/
inductive LangValue : List Nat → List Nat → Prop
  | quoted {q : Nat} {v b : List Nat} : IsQuote q → v ≠ [] → (∀ c ∈ v, ValueChar c) → LangValue (q :: v ++ q :: b) v
  | bare {v b : List Nat} : v ≠ [] → (∀ c ∈ v, ValueChar c) → b = [] ∨ b.head? = some 32 → LangValue (v ++ b) v

/-- Attributes that R can pass one by one before `lang=` (sec-istypescriptsource): each with a name, a value, which can
    contain `>` when it is quoted, and white space. -/
inductive Pairs : List Nat → Prop
  | nil : Pairs []
  | quoted {name v w a : List Nat} {q : Nat} : name ≠ [] → (∀ c ∈ name, c ∉ [61, 62, 39, 34, 47]) → IsQuote q → q ∉ v →
      w ≠ [] → (∀ c ∈ w, WhiteSpace c) → Pairs a → Pairs (name ++ 61 :: q :: v ++ q :: w ++ a)
  | bare {name v w a : List Nat} : name ≠ [] → (∀ c ∈ name, c ∉ [61, 62, 39, 34, 47]) → v ≠ [] →
      (∀ c ∈ v, c ≠ 62 ∧ ¬ WhiteSpace c) → w ≠ [] → (∀ c ∈ w, WhiteSpace c) → Pairs a → Pairs (name ++ 61 :: v ++ w ++ a)

/-- **`z` is the text between `<script` and `>` of a start tag with one `lang` attribute, whose value is `v`**
    (sec-script-element, sec-istypescriptsource): white space `w`, other attributes `a`, `lang=`, and the
    value with what follows it, `y`. Before `lang`, either no value contains `>`, or all attributes have values. -/
inductive LangTag : List Nat → List Nat → Prop
  | mk {w a y v : List Nat} : w ≠ [] → (∀ c ∈ w, WhiteSpace c) → 62 ∉ a ∨ Pairs a → LangValue y v →
      Closed (w ++ a ++ langOpen ++ y) → NoLang (w ++ a) → NoLang y → LangTag (w ++ a ++ langOpen ++ y) v

theorem exists_many1 {p : Nat → Bool} {u s : List Nat} (h0 : u ≠ []) (hu : ∀ c ∈ u, p c = true) : s ∈ many1 p (u ++ s) := by
  obtain ⟨d, w, rfl⟩ := List.exists_cons_of_ne_nil h0
  exact many1_mem.mpr ⟨d, w, rfl, hu d (by simp), fun c hc => hu c (by simp [hc])⟩

theorem name_ok {c : Nat} (h : c ∉ [61, 62, 39, 34, 47]) : (!([61, 62, 39, 34, 47].contains c)) = true := by
  simpa using h

/-- R passes the attributes `Pairs` (sec-istypescriptsource). -/
theorem Pairs.pass {a : List Nat} (h : Pairs a) (s : List Nat) : ∀ n, a.length ≤ n → s ∈ tsAttrs n (a ++ s) := by
  have one : ∀ {t x : List Nat} {n k : Nat}, x ∈ tsAttr t → (∀ n, k ≤ n → s ∈ tsAttrs n x) → k + 1 ≤ n → s ∈ tsAttrs n t := by
    intro t x n k h1 h2 hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨x, h1, h2 n (by omega)⟩))
  induction h with
  | nil =>
    intro n _
    cases n <;> simp [tsAttrs]
  | @quoted name v w a q h0 hn hq hv hw0 hw _ ih =>
    intro n hle
    simp only [List.length_append, List.length_cons] at hle
    refine one (x := a ++ s) (k := a.length) ?_ ih (by omega)
    refine List.mem_flatMap.mpr ⟨61 :: q :: v ++ q :: w ++ a ++ s, ?_, List.mem_flatMap.mpr
      ⟨q :: v ++ q :: w ++ a ++ s, eat_mem.mpr (by simp), List.mem_flatMap.mpr ⟨w ++ (a ++ s), ?_, ?_⟩⟩⟩
    · have := exists_many1 (s := 61 :: q :: v ++ q :: w ++ a ++ s) h0 fun c hc => name_ok (hn c hc)
      simpa using this
    · have hmem : w ++ (a ++ s) ∈ quotedValue q (q :: v ++ q :: w ++ a ++ s) :=
        List.mem_flatMap.mpr ⟨v ++ q :: w ++ a ++ s, eat_mem.mpr (by simp), List.mem_flatMap.mpr
          ⟨q :: w ++ a ++ s, many_mem.mpr ⟨v, by simp, fun c hc => by
            have : c ≠ q := fun h => hv (h ▸ hc)
            simpa using this⟩, eat_mem.mpr (by simp)⟩⟩
      rcases hq with rfl | rfl
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hmem)))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hmem)))
    · exact exists_many1 hw0 fun c hc => isWs_iff.mpr (hw c hc)
  | @bare name v w a h0 hn hv0 hv hw0 hw _ ih =>
    intro n hle
    simp only [List.length_append, List.length_cons] at hle
    refine one (x := a ++ s) (k := a.length) ?_ ih (by omega)
    refine List.mem_flatMap.mpr ⟨61 :: v ++ w ++ a ++ s, ?_, List.mem_flatMap.mpr
      ⟨v ++ w ++ a ++ s, eat_mem.mpr (by simp), List.mem_flatMap.mpr ⟨w ++ (a ++ s), ?_, ?_⟩⟩⟩
    · have := exists_many1 (s := 61 :: v ++ w ++ a ++ s) h0 fun c hc => name_ok (hn c hc)
      simpa using this
    · refine List.mem_append.mpr (.inr ?_)
      have := exists_many1 (p := fun c => c != 62 && !Pkg00Front03.isWs c) (s := w ++ (a ++ s)) hv0 fun c hc => by
        have h1 := hv c hc
        have h2 : Pkg00Front03.isWs c = false := by
          rw [Bool.eq_false_iff]; exact fun h => h1.2 (isWs_iff.mp h)
        simp [h1.1, h2]
      simpa using this
    · exact exists_many1 hw0 fun c hc => isWs_iff.mpr (hw c hc)

/-- The first result of a search in which every branch gives nothing or `v` first (sec-istypescriptsource). -/
theorem head_flatMap {α β : Type} {f : α → List β} {v : β} : ∀ {l : List α},
    (∀ x ∈ l, f x = [] ∨ (f x).head? = some v) → (∃ x ∈ l, (f x).head? = some v) → (l.flatMap f).head? = some v
  | [], _, h => by simp at h
  | x :: l, h1, h2 => by
    rw [List.flatMap_cons, List.head?_append]
    rcases h1 x (by simp) with h | h
    · rw [h]
      obtain ⟨y, hy, hy'⟩ := h2
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [h] at hy'; cases hy'
      · simpa using head_flatMap (fun z hz => h1 z (by simp [hz])) ⟨y, hy, hy'⟩
    · rw [h]; rfl

/-- A greedy repetition gives the longest match first (sec-istypescriptsource). -/
theorem many_head {p : Nat → Bool} : ∀ {u s : List Nat}, (∀ c ∈ u, p c = true) → (∀ c, s.head? = some c → p c = false) →
    (many p (u ++ s)).head? = some s
  | [], [], _, _ => rfl
  | [], c :: s, _, h => by simp [many, h c rfl]
  | c :: u, s, hu, h => by
    have ih := many_head (u := u) (s := s) (fun d hd => hu d (by simp [hd])) h
    simp only [List.cons_append, many, hu c (by simp), ite_true, List.head?_append, ih]
    rfl

theorem value_head {v s : List Nat} (h0 : v ≠ []) (hv : ∀ c ∈ v, ValueChar c)
    (hs : ∀ c, s.head? = some c → ¬ ValueChar c) : (tsValue (v ++ s)).head? = some (v, s) := by
  obtain ⟨d, u, rfl⟩ := List.exists_cons_of_ne_nil h0
  have hp : ∀ c, ValueChar c → (!([34, 39, 32, 62].contains c)) = true := by
    intro c h; obtain ⟨h1, h2, h3, h4⟩ := h; simp [h1, h2, h3, h4]
  have hn : ∀ c, ¬ ValueChar c → (!([34, 39, 32, 62].contains c)) = false := by
    intro c h
    simp only [ValueChar] at h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h1 := many_head (p := fun c => !([34, 39, 32, 62].contains c)) (u := u) (s := s)
    (fun c hc => hp c (hv c (by simp [hc]))) (fun c hc => hn c (hs c hc))
  unfold tsValue
  rw [List.cons_append]
  simp only [many1, hp d (hv d (by simp)), ite_true, List.head?_map, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    and_true]
  rw [show (d :: (u ++ s)).length - s.length = (d :: u).length by simp; omega]
  exact List.take_left' (l₁ := d :: u) (l₂ := s) rfl

theorem after_value {s : List Nat} (h : 62 ∈ s) (v : List Nat) :
    (((many (· != 62) s).flatMap (eat [62])).map fun _ => v).head? = some v := by
  obtain ⟨a, b, rfl, ha⟩ := List.eq_append_cons_of_mem h
  have hm : b ∈ (many (· != 62) (a ++ 62 :: b)).flatMap (eat [62]) :=
    List.mem_flatMap.mpr ⟨62 :: b, many_mem.mpr ⟨a, rfl, fun c hc => by
      have : c ≠ 62 := fun h => ha (h ▸ hc)
      simpa using this⟩, eat_mem.mpr rfl⟩
  cases hl : (many (· != 62) (a ++ 62 :: b)).flatMap (eat [62]) with
  | nil => rw [hl] at hm; cases hm
  | cons c l => rfl

/-- The first text that the second group of R captures after `lang=` is the value (sec-istypescriptsource). -/
theorem LangValue.head {y v : List Nat} (h : LangValue y v) : (tsLang (y ++ 62 :: rest)).head? = some v := by
  have first : ∀ {q s x : List Nat}, v ≠ [] → (∀ c ∈ v, ValueChar c) → (∀ c, s.head? = some c → ¬ ValueChar c) → s = q ++ x →
      62 ∈ x → ((tsValue (v ++ s)).flatMap fun p => (eat q p.2).flatMap fun s =>
        ((many (· != 62) s).flatMap (eat [62])).map fun _ => p.1).head? = some v := by
    intro q s x h0 hv hs he hx
    have h1 := value_head h0 hv hs
    cases hl : tsValue (v ++ s) with
    | nil => rw [hl] at h1; cases h1
    | cons p l =>
      rw [hl] at h1
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.flatMap_cons, List.head?_append]
      have h2 : eat q s = [x] := by
        subst he
        clear hl hs
        induction q with
        | nil => rfl
        | cons c q ih => simp [eat, ih]
      simp only [h2, List.flatMap_cons, List.flatMap_nil, List.append_nil, after_value hx]
      rfl
  cases h with
  | @quoted q v b hq h0 hv =>
    unfold tsLang
    have hq' : q = 34 ∨ q = 39 := hq
    simp only [List.cons_append, hq', ite_true, List.append_assoc]
    rw [List.head?_append]
    have := first (q := [q]) (s := q :: (b ++ 62 :: rest)) (x := b ++ 62 :: rest) h0 hv
      (by rintro c ⟨⟩ ⟨h1, h2, -⟩; exact hq'.elim h1 h2) rfl (by simp)
    rw [this]; rfl
  | @bare _ b h0 hv hb =>
    obtain ⟨d, u, rfl⟩ := List.exists_cons_of_ne_nil h0
    have hd := hv d (by simp)
    unfold tsLang
    have hq' : ¬ (d = 34 ∨ d = 39) := by rintro (h | h); exact hd.1 h; exact hd.2.1 h
    simp only [List.cons_append, hq', ite_false, List.nil_append, List.append_assoc]
    refine first (q := []) (s := b ++ 62 :: rest) (x := b ++ 62 :: rest) h0 hv (fun c hc h => ?_) rfl (by simp)
    rcases hb with rfl | hb
    · cases hc; exact h.2.2.2 rfl
    · rw [List.head?_append, hb] at hc; cases hc; exact h.2.2.1 rfl

/-- `lang=` occurs once in the start tag (sec-istypescriptsource). -/
theorem lang_once {a y l t : List Nat} (h1 : NoLang a) (h2 : NoLang y) (h : a ++ langOpen ++ y = l ++ langOpen ++ t) : t = y := by
  rw [List.append_assoc, List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨k, h3, h4⟩ | ⟨k, h3, h4⟩
  · -- the other occurrence begins after this one
    match k, h4 with
    | [], h4 => simpa [langOpen] using h4.symm
    | [x1], h4 => simp [langOpen] at h4
    | [x1, x2], h4 => simp [langOpen] at h4
    | [x1, x2, x3], h4 => simp [langOpen] at h4
    | [x1, x2, x3, x4], h4 => simp [langOpen] at h4
    | x1 :: x2 :: x3 :: x4 :: x5 :: k, h4 =>
      simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h4
      exact absurd (by simpa [langOpen] using h4.2.2.2.2.2) (h2 k t)
  · match k, h4 with
    | [], h4 => simpa [langOpen] using h4
    | [x1], h4 => simp [langOpen] at h4
    | [x1, x2], h4 => simp [langOpen] at h4
    | [x1, x2, x3], h4 => simp [langOpen] at h4
    | [x1, x2, x3, x4], h4 => simp [langOpen] at h4
    | x1 :: x2 :: x3 :: x4 :: x5 :: k, h4 =>
      simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h4
      exact absurd (by rw [h3]; simp [langOpen]) (h1 l k)

/-- **A `script` start tag with a `lang` attribute matches R, and R captures its value first**
    (sec-istypescriptsource), whatever the other attributes are and whatever follows the tag. -/
theorem lang_script {z v : List Nat} (h : LangTag z v) : (tsScript (scriptOpen ++ z ++ 62 :: rest)).head? = some v := by
  obtain @⟨w, a, y, v, hw0, hw, ha, hy, hz, h1, h2⟩ := h
  have hone : eat scriptOpen (scriptOpen ++ (w ++ a ++ langOpen ++ y) ++ 62 :: rest) =
      [w ++ a ++ langOpen ++ y ++ 62 :: rest] := by
    simp [scriptOpen, eat]
  unfold tsScript
  rw [hone, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  -- what is read at a place where `lang=` begins
  have inner : ∀ s2 ∈ many1 Pkg00Front03.isWs (w ++ a ++ langOpen ++ y ++ 62 :: rest), ∀ s3 ∈ many (· != 62) s2 ++ tsAttrs s2.length s2,
      (eat langOpen s3).flatMap tsLang = [] ∨ ((eat langOpen s3).flatMap tsLang).head? = some v := by
    intro s2 h3 s3 h4
    by_cases hl : ∃ t, s3 = langOpen ++ t
    · obtain ⟨t, rfl⟩ := hl
      obtain ⟨l, t', h5, rfl⟩ := tsScript_parts hz h3 h4 rfl
      obtain rfl := lang_once h1 h2 h5
      right
      have : eat langOpen (langOpen ++ (t' ++ 62 :: rest)) = [t' ++ 62 :: rest] := by simp [langOpen, eat]
      rw [this, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hy.head
    · left
      have : eat langOpen s3 = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => hl ⟨t, eat_mem.mp ht⟩
      rw [this]; rfl
  have hit : ((eat langOpen (langOpen ++ (y ++ 62 :: rest))).flatMap tsLang).head? = some v := by
    have : eat langOpen (langOpen ++ (y ++ 62 :: rest)) = [y ++ 62 :: rest] := by simp [langOpen, eat]
    rw [this, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hy.head
  have hs2 : a ++ (langOpen ++ (y ++ 62 :: rest)) ∈ many1 Pkg00Front03.isWs (w ++ a ++ langOpen ++ y ++ 62 :: rest) := by
    have := exists_many1 (p := Pkg00Front03.isWs) (s := a ++ (langOpen ++ (y ++ 62 :: rest))) hw0 fun c hc => isWs_iff.mpr (hw c hc)
    simpa using this
  have hs3 : langOpen ++ (y ++ 62 :: rest) ∈ many (· != 62) (a ++ (langOpen ++ (y ++ 62 :: rest))) ++
      tsAttrs (a ++ (langOpen ++ (y ++ 62 :: rest))).length (a ++ (langOpen ++ (y ++ 62 :: rest))) := by
    rcases ha with ha | ha
    · exact List.mem_append.mpr (.inl (many_mem.mpr ⟨a, rfl, fun c hc => by
        have : c ≠ 62 := fun h => ha (h ▸ hc)
        simpa using this⟩))
    · exact List.mem_append.mpr (.inr (ha.pass _ _ (by simp)))
  refine head_flatMap (fun s2 h3 => ?_) ⟨_, hs2, head_flatMap (inner _ hs2) ⟨_, hs3, hit⟩⟩
  by_cases hn : ∃ s3 ∈ many (· != 62) s2 ++ tsAttrs s2.length s2, ((eat langOpen s3).flatMap tsLang).head? = some v
  · exact .inr (head_flatMap (inner s2 h3) hn)
  · refine .inl (List.flatMap_eq_nil_iff.mpr fun s3 h4 => (inner s2 h3 s3 h4).resolve_right fun h => hn ⟨s3, h4, h⟩)

end

/-! ## From left to right -/

theorem afterComment_le : ∀ {s r : List Nat}, afterComment s = some r → r.length ≤ s.length
  | [], _, h => by cases h
  | c :: s, r, h => by
    unfold afterComment at h
    split at h
    · cases h; simp; omega
    · have := afterComment_le h; simp; omega

theorem open_le {s t : List Nat} (h : (eat [60, 33, 45, 45] s).head? = some t) : s = [60, 33, 45, 45] ++ t := by
  have : t ∈ eat [60, 33, 45, 45] s := List.mem_of_head? h
  exact eat_mem.mp this

/-- More positions than the text has change nothing (sec-istypescriptsource). -/
theorem isTsFrom_eq : ∀ {n m : Nat} {s : List Nat}, s.length ≤ n → s.length ≤ m → isTsFrom n s = isTsFrom m s := by
  intro n
  induction n with
  | zero =>
    intro m s h _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    cases m <;> rfl
  | succ n ih =>
    intro m s h1 h2
    cases s with
    | nil => cases m <;> rfl
    | cons c s =>
      cases m with
      | zero => simp at h2
      | succ m =>
        simp only [List.length_cons] at h1 h2
        unfold isTsFrom
        cases hc : (eat [60, 33, 45, 45] (c :: s)).head?.bind afterComment with
        | some r =>
          simp only
          obtain ⟨t, h3, h4⟩ := Option.bind_eq_some_iff.mp hc
          have h5 := congrArg List.length (open_le h3)
          have h6 := afterComment_le h4
          simp at h5
          exact ih (by omega) (by omega)
        | none =>
          simp only
          split
          · rfl
          · exact ih (by omega) (by omega)

/-- The text `<!--` ... begins no comment, or R goes on at the next code point: a position that does not match
    (sec-istypescriptsource). -/
theorem isTs_skip {c : Nat} {s : List Nat} (h1 : ∀ t, c :: s ≠ [60, 33, 45, 45] ++ t) (h2 : tsScript (c :: s) = []) :
    isTs (c :: s) = isTs s := by
  have h3 : eat [60, 33, 45, 45] (c :: s) = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => h1 t (eat_mem.mp ht)
  unfold isTs
  rw [List.length_cons, isTsFrom, h3, h2]
  rfl

theorem isTs_comment {c r : List Nat} (h : afterComment (c ++ [45, 45, 62] ++ r) = some r) :
    isTs ([60, 33, 45, 45] ++ c ++ [45, 45, 62] ++ r) = isTs r := by
  have h3 : eat [60, 33, 45, 45] (60 :: (33 :: 45 :: 45 :: (c ++ [45, 45, 62] ++ r))) = [c ++ [45, 45, 62] ++ r] := by
    simp [eat]
  have e : [60, 33, 45, 45] ++ c ++ [45, 45, 62] ++ r = 60 :: (33 :: 45 :: 45 :: (c ++ [45, 45, 62] ++ r)) := by simp
  unfold isTs
  rw [e, List.length_cons, isTsFrom, h3]
  simp only [List.head?_cons, Option.bind_some, h]
  exact isTsFrom_eq (by simp; omega) (Nat.le_refl _)

theorem isTs_tag {s v : List Nat} (h : (tsScript (scriptOpen ++ s)).head? = some v) :
    isTs (scriptOpen ++ s) = (v == [116, 115]) := by
  have e : scriptOpen ++ s = 60 :: (115 :: ([99, 114, 105, 112, 116] ++ s)) := rfl
  rw [e] at h ⊢
  unfold isTs
  rw [List.length_cons, isTsFrom, h]
  simp [eat]

/-- `p` and `w` have different code points at some place, so that no continuation of `p` begins with `w`
    (sec-istypescriptsource). -/
def Differs (w p : List Nat) : Prop := ∃ u c d x y, w = u ++ c :: x ∧ p = u ++ d :: y ∧ c ≠ d

theorem Differs.ne {w p : List Nat} (h : Differs w p) (r t : List Nat) : p ++ r ≠ w ++ t := by
  obtain ⟨u, c, d, x, y, rfl, rfl, hne⟩ := h
  intro e
  rw [List.append_assoc, List.append_assoc] at e
  have := List.append_cancel_left e
  simp only [List.cons_append, List.cons.injEq] at this
  exact hne this.1.symm

/-- The content of an HTML comment (sec-istypescriptsource): with the `--` that follows, it has no `-->`. -/
def CommentText (c : List Nat) : Prop := ∀ l t, c ++ [45, 45] ≠ l ++ [45, 45, 62] ++ t

/-- `script` as code points (sec-script-element). -/
def scriptName : List Nat := [115, 99, 114, 105, 112, 116]

/-- **A text in which no `script` start tag with a `lang` attribute occurs outside HTML comments** (ts.lang-any-script,
    sec-istypescriptsource). It can contain comments with any text, start tags of `script` elements without `lang`, with
    their contents, and any other `<`. -/
inductive Silent : List Nat → Prop
  | nil : Silent []
  | char {c : Nat} {p : List Nat} : c ≠ 60 → Silent p → Silent (c :: p)
  | comment {c p : List Nat} : CommentText c → Silent p → Silent ([60, 33, 45, 45] ++ c ++ [45, 45, 62] ++ p)
  /-- a `<` that begins neither `<!--` nor `<script` and white space -/
  | lt {p : List Nat} : Differs [33, 45, 45] p → Differs scriptName p ∨ (∃ d y, p = scriptName ++ d :: y ∧ ¬ WhiteSpace d) →
      Silent p → Silent (60 :: p)
  | script {z p : List Nat} : Closed z → NoLang z → Silent (z ++ 62 :: p) → Silent (scriptOpen ++ z ++ 62 :: p)

theorem comment_end : ∀ {c : List Nat}, CommentText c → ∀ r, afterComment (c ++ [45, 45, 62] ++ r) = some r
  | [], _, r => by simp [afterComment, List.isPrefixOf]
  | d :: c, h, r => by
    have h1 : CommentText c := by
      intro l t e
      exact h (d :: l) t (by simp only [List.cons_append, e])
    rw [List.cons_append, List.cons_append, afterComment]
    have h2 : [45, 45, 62].isPrefixOf (d :: (c ++ [45, 45, 62] ++ r)) = false := by
      rw [Bool.eq_false_iff]
      intro hp
      match c, h with
      | [], h => simp [List.isPrefixOf] at hp
      | [x], h => simp [List.isPrefixOf] at hp
      | x :: y :: c, h =>
        simp [List.isPrefixOf] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact h [] (c ++ [45, 45]) (by simp)
    rw [h2]
    exact comment_end h1 r

/-- **A silent text does not decide [TS]** (ts.lang-any-script): what follows it does. -/
theorem Silent.skip {p : List Nat} (h : Silent p) (r : List Nat) : isTs (p ++ r) = isTs r := by
  induction h with
  | nil => rfl
  | @char c p hc _ ih =>
    rw [List.cons_append, isTs_skip (by intro t e; simp at e; exact hc e.1) (by simp [tsScript, scriptOpen, eat, Ne.symm hc])]
    exact ih
  | @comment c p hc _ ih =>
    rw [List.append_assoc ([60, 33, 45, 45] ++ c ++ [45, 45, 62])]
    rw [isTs_comment (comment_end hc _)]
    exact ih
  | @lt p h1 h2 _ ih =>
    rw [List.cons_append, isTs_skip]
    · exact ih
    · intro t e
      refine h1.ne r t ?_
      simpa using e
    · refine List.eq_nil_iff_forall_not_mem.mpr fun v h => ?_
      obtain ⟨s1, h3, h⟩ := List.mem_flatMap.mp h
      obtain ⟨s2, h4, -⟩ := List.mem_flatMap.mp h
      rw [eat_mem] at h3
      have h3 : p ++ r = scriptName ++ s1 := by simpa [scriptOpen, scriptName] using h3
      rcases h2 with h2 | ⟨d, y, rfl, hd⟩
      · exact h2.ne r s1 h3
      · rw [List.append_assoc] at h3
        obtain rfl := List.append_cancel_left h3
        obtain ⟨d', u, h5, h6, -⟩ := many1_mem.mp h4
        simp only [List.cons_append, List.cons.injEq] at h5
        exact hd (h5.1 ▸ isWs_iff.mp h6)
  | @script z p hz hn _ ih =>
    have e : scriptOpen ++ z ++ 62 :: p ++ r = 60 :: (scriptName ++ (z ++ 62 :: p ++ r)) := by simp [scriptOpen, scriptName]
    have h0 : tsScript (scriptOpen ++ z ++ 62 :: p ++ r) = [] := by
      have := no_lang_script (rest := p ++ r) hz hn
      simpa using this
    rw [e] at h0 ⊢
    rw [isTs_skip (by intro t e; simp [scriptName] at e) h0]
    have : ∀ c ∈ scriptName, c ≠ 60 := by decide
    generalize scriptName = m at this
    clear h0 e
    induction m with
    | nil => exact ih
    | cons c m ihm =>
      have hc := this c (by simp)
      rw [List.cons_append, isTs_skip (by intro t e; simp at e; exact hc e.1) (by simp [tsScript, scriptOpen, eat, Ne.symm hc])]
      exact ihm fun d hd => this d (by simp [hd])

/-- **ts.lang-any-script**, on IsTypeScriptSource: the first `script` start tag with a `lang` attribute outside HTML
    comments decides [TS] for the source text, whichever script it begins, and whatever follows it, such as another
    script with another `lang` attribute. [TS] is true if and only if its value is `ts`. -/
theorem first_lang_decides {p z v : List Nat} (hp : Silent p) (h : LangTag z v) (rest : List Nat) :
    isTs (p ++ (scriptOpen ++ z ++ 62 :: rest)) = decide (v = [116, 115]) := by
  rw [hp.skip, List.append_assoc, isTs_tag (by rw [← List.append_assoc]; exact lang_script h)]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- **Without a `lang` attribute [TS] is false** (ts.no-lang, sec-istypescriptsource). -/
theorem no_lang_false {p : List Nat} (hp : Silent p) : isTs p = false := by
  have := hp.skip []
  rw [List.append_nil] at this
  rw [this]; rfl

end SvelteSyntax.Pkg03Scoping08
