/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: what IsTypeScriptSource (sec-istypescriptsource) says about
  the text of a component.

  `LangValue` is the text of `lang=`, a value and a `>` after it. `captured_last`, `captured_chain`, `captured_none` and
  `captured_spec` say which value the second alternative of R captures at a `<script`: that of the last `lang=`
  before the first `>`, or, when there is none, one after attributes whose quoted values contain a `>`. `Decides` is
  the search of the clause, position by position, and `isTs_iff` that `isTs` is it.
-/
import SvelteSyntax.Pkg01SourceText08Regex

namespace SvelteSyntax.Pkg01SourceText08

open SvelteSyntax SvelteSyntax.Pkg00Front03
open SvelteSyntax.Pkg00Front01 (WhiteSpace)

/-- A code point of the value in R: `[^"' >]` (sec-istypescriptsource). -/
def valueChar (c : Nat) : Bool := !([34, 39, 32, 62].contains c)

/-- **`lang=` is followed by `t`, whose value is `v`** (sec-istypescriptsource): the longest run of code points
    other than quotation marks, U+0020 and `>`, in quotation marks of one kind or without any, and a `>` somewhere after it. -/
inductive LangValue (t v : List Nat) : Prop
  | quoted {q : Nat} {z : List Nat} : q = 34 ∨ q = 39 → v ≠ [] → (∀ c ∈ v, valueChar c = true) → 62 ∈ z → t = q :: v ++ q :: z →
      LangValue t v
  | unquoted {z : List Nat} : v ≠ [] → (∀ c ∈ v, valueChar c = true) → (∀ c, z.head? = some c → valueChar c = false) → 62 ∈ z →
      t = v ++ z → LangValue t v

/-! ## The head of a repetition -/

theorem many_split {p : Nat → Bool} {z : List Nat} (hz : ∀ c, z.head? = some c → p c = false) : ∀ {u : List Nat}, (∀ c ∈ u, p c = true) →
    ∃ l, many p (u ++ z) = z :: l ∧ ∀ r ∈ l, ∃ d u', r = d :: u' ++ z ∧ p d = true ∧ ∀ c ∈ u', p c = true
  | [], _ => by
    cases z with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons c z => exact ⟨[], by simp [many, hz c rfl], by simp⟩
  | c :: u, h => by
    obtain ⟨l, h1, h2⟩ := many_split hz (u := u) fun d hd => h d (by simp [hd])
    have hc := h c (by simp)
    refine ⟨l ++ [c :: u ++ z], by simp [many, hc, h1], ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h2 r hr
    · exact ⟨c, u, List.mem_singleton.mp hr, hc, fun d hd => h d (by simp [hd])⟩

/-- Every text is a longest run of a class and what follows it. -/
theorem split_run (p : Nat → Bool) (s : List Nat) : ∃ u z, s = u ++ z ∧ (∀ c ∈ u, p c = true) ∧ ∀ c, z.head? = some c → p c = false := by
  refine ⟨s.takeWhile p, s.dropWhile p, List.takeWhile_append_dropWhile.symm, ?_, ?_⟩
  · intro c hc; exact List.all_eq_true.mp List.all_takeWhile c hc
  · intro c hc
    have := List.head?_dropWhile_not p s
    rw [hc] at this; simpa using this

theorem head_flatMap {α β : Type _} {f : α → List β} {v : β} : ∀ {l : List α}, (l.flatMap f).head? = some v → ∃ a ∈ l, (f a).head? = some v
  | [], h => by cases h
  | a :: l, h => by
    rw [List.flatMap_cons, List.head?_append] at h
    cases h1 : (f a).head? with
    | some w => rw [h1] at h; exact ⟨a, by simp, by simpa using h1.trans h⟩
    | none =>
      rw [h1] at h
      obtain ⟨b, hb, h2⟩ := head_flatMap (l := l) h
      exact ⟨b, by simp [hb], h2⟩

/-- `[^>]*>` (sec-istypescriptsource): there is a `>`. -/
theorem gt_tail {s : List Nat} : (many (· != 62) s).flatMap (eat [62]) = [] ↔ 62 ∉ s := by
  constructor
  · intro h hm
    obtain ⟨u, z, rfl, hu, hz⟩ := split_run (· != 62) s
    cases z with
    | nil =>
      have := hu 62 (by simpa using hm)
      simp at this
    | cons c z =>
      have : c = 62 := by simpa using hz c rfl
      subst this
      have h1 : 62 :: z ∈ many (· != 62) (u ++ 62 :: z) := many_mem.mpr ⟨u, rfl, hu⟩
      have := List.flatMap_eq_nil_iff.mp h _ h1
      simp [eat] at this
  · intro h
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    obtain ⟨u, rfl, -⟩ := many_mem.mp hr
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    exact h (by rw [eat_mem.mp hx]; simp)

/-- What `tailOf` does with one way to read the value. -/
def close (q : List Nat) (v : List Nat × List Nat) : List (List Nat) :=
  (eat q v.2).flatMap fun s => ((many (· != 62) s).flatMap (eat [62])).map fun _ => v.1

open Classical in
theorem close_head {q v r : List Nat} : (close q (v, r)).head? = if ∃ s, r = q ++ s ∧ 62 ∈ s then some v else none := by
  unfold close
  simp only [← isPrefixOf_eat]
  by_cases h : q.isPrefixOf r = true
  · obtain ⟨s, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
    simp only [h, ite_true, List.drop_left, List.flatMap_singleton]
    by_cases hs : 62 ∈ s
    · rw [ite_eq_left ⟨s, rfl, hs⟩]
      cases h1 : (many (· != 62) s).flatMap (eat [62]) with
      | nil => exact absurd hs (gt_tail.mp h1)
      | cons a l => rfl
    · rw [ite_eq_right, gt_tail.mpr hs]; · rfl
      rintro ⟨t, ht, h2⟩
      exact hs (List.append_cancel_left ht ▸ h2)
  · rw [ite_eq_right h, ite_eq_right]; · rfl
    rintro ⟨t, rfl, -⟩
    exact h (List.isPrefixOf_iff_prefix.mpr ⟨t, rfl⟩)

open Classical in
theorem tail_head {q u z : List Nat} (hu : ∀ c ∈ u, valueChar c = true) (hz : ∀ c, z.head? = some c → valueChar c = false)
    (hq : ∀ c ∈ q, valueChar c = false) :
    (tailOf q (u ++ z)).head? = if u ≠ [] ∧ ∃ s, z = q ++ s ∧ 62 ∈ s then some u else none := by
  have e : tailOf q (u ++ z) = (tsValue (u ++ z)).flatMap (close q) := rfl
  rw [e, tsValue]
  change (List.flatMap (close q) (List.map _ (many1 valueChar (u ++ z)))).head? = _
  cases u with
  | nil =>
    have : many1 valueChar ([] ++ z) = [] := by
      cases z with
      | nil => rfl
      | cons c z => simp [many1, hz c rfl]
    rw [this]; simp
  | cons c u =>
    have hc := hu c (by simp)
    have h62 : 62 ∉ c :: u := fun h => by have := hu 62 h; simp [valueChar] at this
    obtain ⟨l, h1, h2⟩ := many_split hz (u := u) fun d hd => hu d (by simp [hd])
    simp only [List.cons_append, many1, hc, ite_true, h1, List.map_cons, List.flatMap_cons, List.head?_append, close_head]
    have h3 : List.take ((c :: (u ++ z)).length - z.length) (c :: (u ++ z)) = c :: u := by
      have : (c :: (u ++ z)).length - z.length = (c :: u).length := by simp; omega
      rw [this, ← List.cons_append]; exact List.take_left
    rw [h3]
    by_cases h : ∃ s, z = q ++ s ∧ 62 ∈ s
    · rw [ite_eq_left h, ite_eq_left ⟨by simp, h⟩]; rfl
    · rw [ite_eq_right h, ite_eq_right fun x => h x.2, Option.none_or]
      cases h4 : (List.flatMap (close q) (List.map (fun r => (List.take ((c :: (u ++ z)).length - r.length) (c :: (u ++ z)), r)) l)).head? with
      | none => rfl
      | some v =>
        exfalso
        obtain ⟨a, ha, h5⟩ := head_flatMap h4
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        obtain ⟨d, u', rfl, hd, hu'⟩ := h2 r hr
        rw [close_head] at h5
        split at h5
        · rename_i h6
          obtain ⟨s, h7, h8⟩ := h6
          cases q with
          | nil =>
            simp only [List.nil_append] at h7 h
            subst h7
            refine h ⟨z, rfl, ?_⟩
            rcases List.mem_append.mp h8 with h9 | h9
            · have : valueChar 62 = true := by
                rcases List.mem_cons.mp h9 with rfl | h9
                · exact hd
                · exact hu' _ h9
              simp [valueChar] at this
            · exact h9
          | cons e' q =>
            simp only [List.cons_append, List.cons.injEq] at h7
            rw [h7.1, hq e' (by simp)] at hd; cases hd
        · cases h5

/-- **What R captures after `lang=`** (sec-istypescriptsource). -/
theorem tsLang_iff {t v : List Nat} : (tsLang t).head? = some v ↔ LangValue t v := by
  have hno : ∀ q, q = 34 ∨ q = 39 → valueChar q = false := by rintro q (rfl | rfl) <;> rfl
  have bare : ∀ {t : List Nat}, (tailOf [] t).head? = some v → LangValue t v := by
    intro t h
    obtain ⟨u, z, rfl, hu, hz⟩ := split_run valueChar t
    rw [tail_head hu hz (by simp)] at h
    split at h
    · rename_i h1
      cases h
      obtain ⟨h1, s, rfl, h2⟩ := h1
      exact .unquoted h1 hu hz h2 rfl
    · cases h
  rw [tsLang_eq]
  constructor
  · intro h
    cases t with
    | nil => exact bare h
    | cons c t =>
      simp only at h
      by_cases hc : c = 34 ∨ c = 39
      · rw [ite_eq_left hc, List.head?_append] at h
        cases h1 : (tailOf [c] t).head? with
        | none => rw [h1] at h; exact bare h
        | some w =>
          rw [h1] at h
          cases h
          obtain ⟨u, z, rfl, hu, hz⟩ := split_run valueChar t
          rw [tail_head hu hz (by simpa using hno c hc)] at h1
          split at h1
          · rename_i h2
            cases h1
            obtain ⟨h2, s, rfl, h3⟩ := h2
            exact .quoted hc h2 hu h3 rfl
          · cases h1
      · rw [ite_eq_right hc] at h
        exact bare h
  · intro h
    cases h with
    | @quoted q z hq hv hc hz ht =>
      subst ht
      simp only [List.cons_append]
      have h1 := tail_head (q := [q]) (u := v) (z := q :: z) hc (by rintro c ⟨⟩; exact hno q hq) (by simpa using hno q hq)
      rw [ite_eq_left ⟨hv, z, rfl, hz⟩] at h1
      rw [ite_eq_left hq, List.head?_append, h1]; rfl
    | @unquoted z hv hc hz h62 ht =>
      subst ht
      have h1 := tail_head (q := []) hc hz (by simp)
      rw [ite_eq_left ⟨hv, z, rfl, h62⟩] at h1
      cases v with
      | nil => exact absurd rfl hv
      | cons c v =>
        have : ¬ (c = 34 ∨ c = 39) := fun h => by have := hc c (by simp); rw [hno c h] at this; cases this
        simp only [List.cons_append] at h1 ⊢
        rw [ite_eq_right this]; exact h1

/-- The value is determined (sec-istypescriptsource). -/
theorem LangValue.unique {t v w : List Nat} (h1 : LangValue t v) (h2 : LangValue t w) : v = w := by
  rw [← tsLang_iff] at h1 h2; rw [h1] at h2; exact Option.some.inj h2

/-- No value follows (sec-istypescriptsource). -/
theorem tsLang_nil {t : List Nat} : tsLang t = [] ↔ ∀ v, ¬ LangValue t v := by
  constructor
  · intro h v hv; rw [← tsLang_iff, h] at hv; cases hv
  · intro h
    cases h1 : tsLang t with
    | nil => rfl
    | cons v l => exact absurd (tsLang_iff.mp (by rw [h1]; rfl)) (h v)

/-! ## The start tag -/

/-- What R looks for after an attribute list. -/
def langs (r : List Nat) : List (List Nat) := (eat langOpen r).flatMap tsLang

theorem langs_open (t : List Nat) : langs (langOpen ++ t) = tsLang t := by simp [langs, langOpen, eat]

theorem langs_nil {r : List Nat} : langs r = [] ↔ ∀ t v, r = langOpen ++ t → ¬ LangValue t v := by
  constructor
  · rintro h t v rfl; rw [langs_open] at h; exact tsLang_nil.mp h v
  · intro h
    unfold langs
    rw [List.flatMap_eq_nil_iff]
    intro t ht
    exact tsLang_nil.mpr fun v => h t v (eat_mem.mp ht)

theorem captured_open (s : List Nat) : captured (scriptOpen ++ s) =
    ((many1 Pkg00Front03.isWs s).flatMap fun s => (many (· != 62) s ++ tsAttrs s.length s).flatMap langs).head? := by
  have : eat scriptOpen (scriptOpen ++ s) = [s] := by simp [scriptOpen, eat]
  unfold captured tsScript
  rw [this, List.flatMap_singleton]; rfl

/-- After the white space, the longest run of it decides, if it gives a value. -/
theorem ws_head {w s v : List Nat} (hw : w ≠ []) (hws : ∀ c ∈ w, Pkg00Front03.isWs c = true) {f : List Nat → List (List Nat)}
    (h : (f (s.dropWhile Pkg00Front03.isWs)).head? = some v) : ((many1 Pkg00Front03.isWs (w ++ s)).flatMap f).head? = some v := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c w =>
    obtain ⟨l, h1, -⟩ := many_split (p := Pkg00Front03.isWs) (z := s.dropWhile Pkg00Front03.isWs) (u := w ++ s.takeWhile Pkg00Front03.isWs)
      (fun c hc => by have := List.head?_dropWhile_not Pkg00Front03.isWs s; rw [hc] at this; simpa using this)
      (fun d hd => by
        rcases List.mem_append.mp hd with hd | hd
        · exact hws d (by simp [hd])
        · exact List.all_eq_true.mp List.all_takeWhile d hd)
    rw [List.append_assoc, List.takeWhile_append_dropWhile] at h1
    simp only [List.cons_append, many1, hws c (by simp), ite_true, h1, List.flatMap_cons, List.head?_append, h, Option.some_or]

theorem dropWhile_part {p : Nat → Bool} {c : Nat} (hc : p c = false) (y : List Nat) : ∀ (x : List Nat),
    ∃ x' x'', x = x'' ++ x' ∧ (x ++ c :: y).dropWhile p = x' ++ c :: y
  | [] => ⟨[], [], rfl, by simp [hc]⟩
  | d :: x => by
    by_cases h : p d = true
    · obtain ⟨x', x'', h1, h2⟩ := dropWhile_part hc y x
      exact ⟨x', d :: x'', by rw [h1]; rfl, by simp [h, h2]⟩
    · exact ⟨d :: x, [], rfl, by simp [h]⟩

/-- The last place before the first `>` that gives a value decides. -/
theorem many_last {v : List Nat} {f : List Nat → List (List Nat)} {b rest : List Nat} (hb : 62 ∉ b) :
    ∀ (y : List Nat) (x : List Nat), b = x ++ y → (f (y ++ 62 :: rest)).head? = some v →
      (∀ x' y', b = x' ++ y' → x.length < x'.length → f (y' ++ 62 :: rest) = []) → f (62 :: rest) = [] ∨ y = [] →
      ((many (· != 62) (x ++ y ++ 62 :: rest)).flatMap f).head? = some v := by
  intro y x hxy hv hl h0
  have hx : ∀ c ∈ x, (c != 62) = true := fun c hc => by
    simp only [bne_iff_ne]; rintro rfl; exact hb (by rw [hxy]; simp [hc])
  have hy : ∀ c ∈ y, (c != 62) = true := fun c hc => by
    simp only [bne_iff_ne]; rintro rfl; exact hb (by rw [hxy]; simp [hc])
  have h1 : ((many (· != 62) (y ++ 62 :: rest)).flatMap f).head? = some v := by
    obtain ⟨l, h2, h3⟩ := many_split (p := (· != 62)) (z := 62 :: rest) (by rintro c ⟨⟩; rfl) hy
    cases y with
    | nil =>
      simp only [List.nil_append] at h2 hv ⊢
      rw [h2, List.flatMap_cons, List.head?_append, hv]; rfl
    | cons c y =>
      have hc := hy c (by simp)
      have hmany : many (· != 62) (c :: y ++ 62 :: rest) = many (· != 62) (y ++ 62 :: rest) ++ [c :: y ++ 62 :: rest] := by
        simp only [List.cons_append, many, hc, ite_true]
      rw [hmany, List.flatMap_append]
      have : (many (· != 62) (y ++ 62 :: rest)).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        obtain ⟨u, h4, h5⟩ := many_mem.mp hr
        rcases List.append_eq_append_iff.mp h4 with ⟨m, h6, h7⟩ | ⟨m, h6, h7⟩
        · cases m with
          | nil =>
            simp only [List.nil_append] at h7
            rw [← h7]; exact h0.resolve_right (by simp)
          | cons d m =>
            simp only [List.cons_append, List.cons.injEq] at h7
            have := h5 62 (by rw [h6]; simp [← h7.1])
            simp at this
        · rw [h7]
          exact hl (x ++ c :: u) m (by rw [hxy, h6]; simp) (by simp)
      rw [this]; simpa using hv
  clear h0 hl hv hxy
  induction x with
  | nil => exact h1
  | cons c x ih =>
    have := ih fun d hd => hx d (by simp [hd])
    simp only [List.cons_append, many, hx c (by simp), ite_true, List.flatMap_append, List.head?_append]
    rw [this]; rfl

/-- **The last `lang=` before the first `>` decides** (sec-istypescriptsource): `[^>]*` takes as much as possible. `x` is any
    text without `>` before `lang=`, and no later `lang=` before the `>` is followed by a value. -/
theorem captured_last {w x t rest v : List Nat} (hw : w ≠ []) (hws : ∀ c ∈ w, Pkg00Front03.isWs c = true) (hx : 62 ∉ x) (ht : 62 ∉ t)
    (hv : LangValue (t ++ 62 :: rest) v)
    (hl : ∀ x' t', x ++ langOpen ++ t = x' ++ langOpen ++ t' → x.length < x'.length → ∀ v', ¬ LangValue (t' ++ 62 :: rest) v') :
    captured (scriptOpen ++ w ++ x ++ langOpen ++ t ++ 62 :: rest) = some v := by
  have e : scriptOpen ++ w ++ x ++ langOpen ++ t ++ 62 :: rest = scriptOpen ++ (w ++ (x ++ 108 :: ([97, 110, 103, 61] ++ t ++ 62 :: rest))) := by
    simp [langOpen]
  rw [e, captured_open]
  refine ws_head hw hws ?_
  obtain ⟨x', x'', h1, h2⟩ := dropWhile_part (p := Pkg00Front03.isWs) (c := 108) (by decide) ([97, 110, 103, 61] ++ t ++ 62 :: rest) x
  rw [h2, List.flatMap_append, List.head?_append]
  have h3 := many_last (v := v) (f := langs) (b := x' ++ (langOpen ++ t)) (rest := rest)
    (by
      intro h
      simp only [List.mem_append] at h
      rcases h with h | h | h
      · exact hx (by rw [h1]; simp [h])
      · simp [langOpen] at h
      · exact ht h)
    (langOpen ++ t) x' rfl (by rw [List.append_assoc, langs_open, tsLang_iff]; exact hv)
    (by
      intro a b hab hlt
      rw [langs_nil]
      intro t' v' h5
      have h62 : ∀ m : List Nat, b ++ 62 :: rest = langOpen ++ t' → ∃ t'', b = langOpen ++ t'' ∧ t' = t'' ++ 62 :: rest := by
        intro _ h
        rcases List.append_eq_append_iff.mp h with ⟨m, h6, h7⟩ | ⟨m, h6, h7⟩
        · cases m with
          | nil => exact ⟨[], by simpa using h6.symm, by simpa using h7.symm⟩
          | cons d m =>
            simp only [List.cons_append, List.cons.injEq] at h7
            have : (62 : Nat) ∈ langOpen := by rw [h6]; simp [← h7.1]
            simp [langOpen] at this
        · exact ⟨m, h6, h7⟩
      obtain ⟨t'', rfl, rfl⟩ := h62 [] h5
      refine hl (x'' ++ a) t'' (by rw [h1]; simp only [List.append_assoc] at hab ⊢; rw [hab]) ?_ v'
      rw [h1]; simp only [List.length_append]; omega)
    (.inl (langs_nil.mpr (by intro t' v' h; simp [langOpen] at h)))
  have e2 : x' ++ 108 :: ([97, 110, 103, 61] ++ t ++ 62 :: rest) = x' ++ (langOpen ++ t) ++ 62 :: rest := by simp [langOpen]
  rw [e2, h3]; rfl

/-- What an attribute list leaves is an end of the text (sec-istypescriptsource). -/
theorem tsAttrs_suffix : ∀ (n : Nat) {s r : List Nat}, r ∈ tsAttrs n s → ∃ u, s = u ++ r := by
  have one : ∀ {s r : List Nat}, r ∈ tsAttr s → ∃ u, s = u ++ r := by
    intro s r h
    obtain ⟨a, h1, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, h2, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c, h3, h4⟩ := List.mem_flatMap.mp h
    have hq : ∀ q, c ∈ quotedValue q b → ∃ u, b = u ++ c := by
      intro q h
      obtain ⟨x, h5, h⟩ := List.mem_flatMap.mp h
      obtain ⟨y, h6, h7⟩ := List.mem_flatMap.mp h
      obtain ⟨u, h6, -⟩ := many_mem.mp h6
      exact ⟨[q] ++ u ++ [q], by rw [eat_mem.mp h5, h6, eat_mem.mp h7]; simp⟩
    have hc : ∃ u, b = u ++ c := by
      simp only [List.mem_append] at h3
      rcases h3 with (h3 | h3) | h3
      · exact hq _ h3
      · exact hq _ h3
      · obtain ⟨d, u, h, -⟩ := many1_mem.mp h3; exact ⟨d :: u, h⟩
    obtain ⟨u, rfl⟩ := hc
    obtain ⟨d, u', rfl, -⟩ := many1_mem.mp h1
    obtain ⟨d', u'', rfl, -⟩ := many1_mem.mp h4
    exact ⟨d :: u' ++ [61] ++ u ++ d' :: u'', by rw [eat_mem.mp h2]; simp⟩
  intro n
  induction n with
  | zero => intro s r h; exact ⟨[], (List.mem_singleton.mp h).symm⟩
  | succ n ih =>
    intro s r h
    simp only [tsAttrs, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨a, h1, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨u, rfl⟩ := one h1
      obtain ⟨u', rfl⟩ := ih h2
      exact ⟨u ++ u', by simp⟩
    · exact ⟨[], rfl⟩

/-- **What a captured value stands for** (sec-istypescriptsource, source.ts.case-sensitive): the text is `<script`, white space, and
    somewhere after it `lang=` with this value, all in lower case. -/
theorem captured_spec {s v : List Nat} (h : captured s = some v) :
    ∃ c x t, WhiteSpace c ∧ s = scriptOpen ++ c :: x ++ langOpen ++ t ∧ LangValue t v := by
  obtain ⟨r, rfl⟩ := captured_start h
  rw [captured_open] at h
  obtain ⟨a, h1, h⟩ := head_flatMap h
  obtain ⟨b, h2, h4⟩ := head_flatMap h
  obtain ⟨t, h3, h5⟩ := head_flatMap (f := tsLang) h4
  obtain ⟨c, u, rfl, hc, -⟩ := many1_mem.mp h1
  have : ∃ u', a = u' ++ b := by
    rcases List.mem_append.mp h2 with h2 | h2
    · obtain ⟨u', h4, -⟩ := many_mem.mp h2; exact ⟨u', h4⟩
    · exact tsAttrs_suffix _ h2
  obtain ⟨u', rfl⟩ := this
  exact ⟨c, u ++ u', t, isWs_iff.mp hc, by rw [eat_mem.mp h3]; simp, tsLang_iff.mp h5⟩

/-! ## Attributes whose values contain `>` -/

/-- The value of an attribute in R (sec-istypescriptsource): between quotation marks of one kind, or a run without white space and `>`
    that does not begin with a quotation mark. -/
inductive ValueText : List Nat → Prop
  | quoted {q : Nat} {u : List Nat} : q = 34 ∨ q = 39 → q ∉ u → ValueText (q :: u ++ [q])
  | unquoted {c : Nat} {u : List Nat} : c ≠ 34 → c ≠ 39 → (∀ d ∈ c :: u, d ≠ 62 ∧ ¬ WhiteSpace d) → ValueText (c :: u)

/-- **Attributes that all have a value** (sec-istypescriptsource): names without `=`, `>`, quotation marks and `/`, `=`, a
    value, which may contain `>` between quotation marks, and white space. -/
inductive Valued : List Nat → Prop
  | nil : Valued []
  | cons {n u w s : List Nat} : n ≠ [] → (∀ c ∈ n, c ≠ 61 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 47) → ValueText u → w ≠ [] →
      (∀ c ∈ w, WhiteSpace c) → (∀ c, s.head? = some c → ¬ WhiteSpace c) → Valued s → Valued (n ++ 61 :: u ++ w ++ s)

theorem Valued.head {s : List Nat} (h : Valued s) : s ≠ [] → ∃ c s', s = c :: s' ∧ c ≠ 61 ∧ c ≠ 62 := by
  intro h0
  cases h with
  | nil => exact absurd rfl h0
  | @cons n u w s hn hc =>
    cases n with
    | nil => exact absurd rfl hn
    | cons c n => exact ⟨c, _, rfl, (hc c (by simp)).1, (hc c (by simp)).2.1⟩

theorem run_unique {p : Nat → Bool} {f : List Nat → List (List Nat)} {u z : List Nat} (hu : u ≠ []) (hp : ∀ c ∈ u, p c = true)
    (hz : ∀ c, z.head? = some c → p c = false) {v : List Nat} (h : (f z).head? = some v) :
    ((many1 p (u ++ z)).flatMap f).head? = some v := by
  cases u with
  | nil => exact absurd rfl hu
  | cons c u =>
    obtain ⟨l, h1, -⟩ := many_split hz (u := u) fun d hd => hp d (by simp [hd])
    simp only [List.cons_append, many1, hp c (by simp), ite_true, h1, List.flatMap_cons, List.head?_append, h, Option.some_or]

/-- The first way to read an attribute (sec-istypescriptsource). -/
theorem tsAttr_first {n u w s : List Nat} (hn : n ≠ []) (hc : ∀ c ∈ n, c ≠ 61 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 47) (hu : ValueText u)
    (hw : w ≠ []) (hws : ∀ c ∈ w, WhiteSpace c) (hs : ∀ c, s.head? = some c → ¬ WhiteSpace c) :
    (tsAttr (n ++ 61 :: u ++ w ++ s)).head? = some s := by
  have hw' : ∀ c ∈ w, Pkg00Front03.isWs c = true := fun c h => isWs_iff.mpr (hws c h)
  have hs' : ∀ c, s.head? = some c → Pkg00Front03.isWs c = false := fun c h => by
    rw [Bool.eq_false_iff]; exact fun h' => hs c h (isWs_iff.mp h')
  have last : (many1 Pkg00Front03.isWs (w ++ s)).head? = some s := by
    have := run_unique (f := fun s => [s]) hw hw' hs' (v := s) rfl
    simpa using this
  have hhead : ∀ c, (w ++ s).head? = some c → WhiteSpace c := by
    intro c h
    cases w with
    | nil => exact absurd rfl hw
    | cons d w => cases h; exact hws _ (by simp)
  have e : n ++ 61 :: u ++ w ++ s = n ++ 61 :: (u ++ (w ++ s)) := by simp
  rw [e]
  unfold tsAttr
  refine run_unique hn (fun c h => ?_) (by rintro c ⟨⟩; rfl) ?_
  · have := hc c h; simp [this]
  simp only [eat, ite_true, List.flatMap_singleton, List.flatMap_append, List.head?_append]
  have none_quoted : ∀ q (c : Nat) (l : List Nat), c ≠ q → quotedValue q (c :: l) = [] := by
    intro q c l h; simp [quotedValue, eat, Ne.symm h]
  have quoted : ∀ q (u : List Nat), q ∉ u → ((quotedValue q (q :: u ++ [q] ++ (w ++ s))).flatMap (many1 Pkg00Front03.isWs)).head? = some s := by
    intro q u hq
    have h1 : eat [q] (q :: u ++ [q] ++ (w ++ s)) = [u ++ q :: (w ++ s)] := by simp [eat]
    obtain ⟨l, h2, h3⟩ := many_split (p := (· != q)) (z := q :: (w ++ s)) (u := u) (by rintro c ⟨⟩; simp)
      (fun c hc => by simp only [bne_iff_ne]; rintro rfl; exact hq hc)
    unfold quotedValue
    rw [h1, List.flatMap_singleton, h2, List.flatMap_cons]
    simp only [eat, ite_true, List.flatMap_append, List.flatMap_singleton, List.head?_append, last, Option.some_or]
  cases hu with
  | @quoted q u hq hqu =>
    have := quoted q u hqu
    rcases hq with rfl | rfl
    · rw [this]; rfl
    · rw [show (39 :: u ++ [39] ++ (w ++ s)) = 39 :: (u ++ [39] ++ (w ++ s)) from rfl] at this ⊢
      rw [none_quoted 34 39 _ (by decide), this]; rfl
  | @unquoted c u h1 h2 h3 =>
    rw [show (c :: u) ++ (w ++ s) = c :: (u ++ (w ++ s)) from rfl, none_quoted 34 c _ h1, none_quoted 39 c _ h2]
    simp only [List.flatMap_nil, List.head?_nil, Option.none_or]
    refine run_unique (u := c :: u) (z := w ++ s) (by simp) (fun d hd => ?_) (fun d hd => ?_) last
    · have := h3 d hd
      have h4 : Pkg00Front03.isWs d = false := by rw [Bool.eq_false_iff]; exact fun h => this.2 (isWs_iff.mp h)
      simp [this.1, h4]
    · simp [isWs_iff.mpr (hhead d hd)]

/-- **After attributes that all have a value, `lang=` is found also behind a `>`** in one of the values
    (sec-istypescriptsource): `p` are the attributes, `t` the text after `lang=`, and no `lang=` before the first
    `>` is followed by a value. Then the last `lang=` that begins an attribute decides. -/
theorem captured_chain {w p t v : List Nat} (hw : w ≠ []) (hws : ∀ c ∈ w, WhiteSpace c) (hp : Valued p)
    (h0 : ∀ c, p.head? = some c → ¬ WhiteSpace c) (hv : LangValue t v)
    (hfirst : ∀ x t', p ++ langOpen ++ t = x ++ langOpen ++ t' → 62 ∉ x → ∀ v', ¬ LangValue t' v')
    (hlater : ∀ n, ∀ r ∈ tsAttr (langOpen ++ t), (tsAttrs n r).flatMap langs = []) :
    captured (scriptOpen ++ w ++ p ++ langOpen ++ t) = some v := by
  rw [show scriptOpen ++ w ++ p ++ langOpen ++ t = scriptOpen ++ (w ++ (p ++ (langOpen ++ t))) by simp, captured_open]
  have hhead : ∀ c, (p ++ (langOpen ++ t)).head? = some c → Pkg00Front03.isWs c = false := by
    intro c hc
    rw [Bool.eq_false_iff]
    intro h
    cases p with
    | nil => cases hc; exact absurd h (by decide)
    | cons d p => cases hc; exact h0 _ rfl (isWs_iff.mp h)
  refine run_unique hw (fun c h => isWs_iff.mpr (hws c h)) hhead ?_
  rw [List.flatMap_append, List.head?_append]
  have h1 : (many (· != 62) (p ++ (langOpen ++ t))).flatMap langs = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    obtain ⟨u, h1, h2⟩ := many_mem.mp hr
    rw [langs_nil]
    rintro t' v' rfl
    exact hfirst u t' (by simpa using h1) (fun h => by simpa using h2 62 h) v'
  have main : ∀ {p : List Nat}, Valued p → ∀ n, p.length ≤ n → ((tsAttrs n (p ++ (langOpen ++ t))).flatMap langs).head? = some v := by
    intro p hp
    induction hp with
    | nil =>
      intro n _
      have h2 : (langs (langOpen ++ t)).head? = some v := by rw [langs_open]; exact tsLang_iff.mpr hv
      cases n with
      | zero => simpa [tsAttrs] using h2
      | succ n =>
        have h3 : ((tsAttr (langOpen ++ t)).flatMap (tsAttrs n)).flatMap langs = [] := by
          rw [List.flatMap_assoc, List.flatMap_eq_nil_iff]
          exact hlater n
        simp only [List.nil_append, tsAttrs, List.flatMap_append, h3, List.flatMap_singleton]
        exact h2
    | @cons n u w s hn hc hu hw hws hs hp ih =>
      intro m hm
      have hlen : s.length + 1 ≤ m := by
        have : n.length ≠ 0 := fun h => hn (List.length_eq_zero_iff.mp h)
        simp only [List.length_append, List.length_cons] at hm; omega
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have h4 := tsAttr_first hn hc hu hw hws (s := s ++ (langOpen ++ t)) (by
        intro c hc
        cases s with
        | nil => cases hc; intro h; exact absurd (isWs_iff.mpr h) (by decide)
        | cons d s => cases hc; exact hs _ rfl)
      rw [← List.append_assoc] at h4
      simp only [tsAttrs, List.flatMap_append, List.head?_append, List.flatMap_assoc]
      cases h5 : tsAttr (n ++ 61 :: u ++ w ++ s ++ (langOpen ++ t)) with
      | nil => rw [h5] at h4; cases h4
      | cons r l =>
        rw [h5] at h4
        cases h4
        rw [List.flatMap_cons, List.head?_append, ih m (by omega)]; rfl
  rw [h1, main hp _ (by simp)]; rfl

/-! ## Start tags without a value of `lang` -/

/-- **Every value that begins with a quotation mark ends in the text** (sec-istypescriptsource): after `=` and a quotation mark, the same one follows.
    So a start tag with such attributes ends at its first `>`, and no attribute that R reads goes beyond it. -/
def Closed (b : List Nat) : Prop := ∀ x q y, b = x ++ 61 :: q :: y → q = 34 ∨ q = 39 → q ∈ y

theorem Closed.right {a b : List Nat} (h : Closed (a ++ b)) : Closed b := fun x q y e hq => h (a ++ x) q y (by rw [e]; simp) hq

/-- A text without quotation marks is closed. -/
theorem Closed.of_none {b : List Nat} (h : ∀ c ∈ b, c ≠ 34 ∧ c ≠ 39) : Closed b := by
  rintro x q y rfl hq
  have := h q (by simp)
  omega

/-- What is read without the `>` is in the text before it. -/
theorem cut_gt {b rest k r : List Nat} (h : b ++ 62 :: rest = k ++ r) (hk : 62 ∉ k) : ∃ m, b = k ++ m ∧ r = m ++ 62 :: rest := by
  rcases List.append_eq_append_iff.mp h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · cases a with
    | nil => exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h1]; simp [← h2.1]) hk
  · exact ⟨a, h1, h2⟩

/-- An attribute that R reads in a start tag ends in it. -/
theorem tsAttr_closed {a r rest : List Nat} (hc : Closed a) (h : r ∈ tsAttr (a ++ 62 :: rest)) : ∃ u b, a = u ++ b ∧ r = b ++ 62 :: rest := by
  obtain ⟨s1, h1, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s2, h2, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s3, h3, h4⟩ := List.mem_flatMap.mp h
  rw [eat_mem] at h2
  subst h2
  obtain ⟨d, u, h1, hd, hu⟩ := many1_mem.mp h1
  have hu : 62 ∉ d :: u ++ [61] := by
    intro hm
    have hx : ∀ c ∈ d :: u, (!([61, 62, 39, 34, 47].contains c)) = true := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hd
      · exact hu c hc
    rcases List.mem_append.mp hm with hm | hm
    · have := hx 62 hm; simp at this
    · simp at hm
  obtain ⟨m, e1, e2⟩ := cut_gt (k := d :: u ++ [61]) (r := s2) (by simpa using h1) hu
  subst e2
  -- the value
  have h5 : ∃ v m', m = v ++ m' ∧ s3 = m' ++ 62 :: rest := by
    have quoted : ∀ q, q = 34 ∨ q = 39 → s3 ∈ quotedValue q (m ++ 62 :: rest) → ∃ v m', m = v ++ m' ∧ s3 = m' ++ 62 :: rest := by
      intro q hq h
      obtain ⟨x, h6, h⟩ := List.mem_flatMap.mp h
      obtain ⟨y, h7, h8⟩ := List.mem_flatMap.mp h
      obtain ⟨z, h9, h10⟩ := many_mem.mp h7
      rw [eat_mem] at h6 h8
      subst h8 h9
      have hz : q ∉ z := fun h => by have := h10 q h; simp at this
      cases m with
      | nil => simp at h6; omega
      | cons c m =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h6
        obtain ⟨rfl, h6⟩ := h6
        have h11 := hc (d :: u) c m (by rw [e1]; simp) hq
        -- the first quotation mark after the one that opens the value
        obtain ⟨y1, y2, h11, h12⟩ : ∃ y1 y2, m = y1 ++ c :: y2 ∧ c ∉ y1 := by
          obtain ⟨v, z', h13, h14, h15⟩ := split_run (fun d => d != c) m
          cases z' with
          | nil =>
            have := h14 c (by rw [List.append_nil] at h13; rw [← h13]; exact h11)
            simp at this
          | cons e z' =>
            have := h15 e rfl
            simp only [bne_eq_false_iff_eq] at this
            subst this
            exact ⟨v, z', h13, fun h => by have := h14 _ h; simp at this⟩
        subst h11
        have := split_at (a := y1) (b := z) (c := c) (x := y2 ++ 62 :: rest) (y := s3) h12 hz (by simpa using h6)
        exact ⟨c :: y1 ++ [c], y2, by simp, this.2.symm⟩
    simp only [List.mem_append] at h3
    rcases h3 with (h3 | h3) | h3
    · exact quoted _ (.inl rfl) h3
    · exact quoted _ (.inr rfl) h3
    · obtain ⟨d1, u1, h6, h7, h8⟩ := many1_mem.mp h3
      refine (cut_gt (k := d1 :: u1) h6 fun h => ?_).elim fun m' h => ⟨_, m', h⟩
      have : ((62 : Nat) != 62 && !Pkg00Front03.isWs 62) = true := by
        rcases List.mem_cons.mp h with h | h
        · rw [← h] at h7; exact h7
        · exact h8 _ h
      simp at this
  obtain ⟨v, m', rfl, rfl⟩ := h5
  obtain ⟨d2, u2, h6, h7, h8⟩ := many1_mem.mp h4
  obtain ⟨m2, rfl, rfl⟩ := cut_gt (k := d2 :: u2) h6 (by
    intro h
    have : Pkg00Front03.isWs 62 = true := by
      rcases List.mem_cons.mp h with h | h
      · rw [← h] at h7; exact h7
      · exact h8 _ h
    exact absurd this (by decide))
  exact ⟨d :: u ++ [61] ++ v ++ (d2 :: u2), m2, by rw [e1]; simp, rfl⟩

theorem tsAttrs_closed {rest : List Nat} : ∀ (n : Nat) {a r : List Nat}, Closed a → r ∈ tsAttrs n (a ++ 62 :: rest) →
    ∃ u b, a = u ++ b ∧ r = b ++ 62 :: rest
  | 0, a, r, _, h => ⟨[], a, rfl, List.mem_singleton.mp h⟩
  | n + 1, a, r, hc, h => by
    simp only [tsAttrs, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨s, h1, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨u, b, rfl, rfl⟩ := tsAttr_closed hc h1
      obtain ⟨u', b', rfl, rfl⟩ := tsAttrs_closed n hc.right h2
      exact ⟨u ++ u', b', by simp, rfl⟩
    · exact ⟨[], a, rfl, rfl⟩

theorem captured_nil {b rest : List Nat}
    (hin : ∀ u b', b = u ++ b' → (∀ c ∈ u, Pkg00Front03.isWs c = true) → ∀ n, ∀ r ∈ tsAttrs n (b' ++ 62 :: rest),
      ∃ u m, b' = u ++ m ∧ r = m ++ 62 :: rest)
    (hl : ∀ x t, b = x ++ langOpen ++ t → ∀ v, ¬ LangValue (t ++ 62 :: rest) v) :
    captured (scriptOpen ++ b ++ 62 :: rest) = none := by
  rw [List.append_assoc, captured_open, List.head?_eq_none_iff, List.flatMap_eq_nil_iff]
  intro s hs
  obtain ⟨d, w, h1, hd, hw⟩ := many1_mem.mp hs
  -- the white space is in `b`
  have h2 : ∃ b', s = b' ++ 62 :: rest ∧ b = d :: w ++ b' := by
    have h62 : 62 ∉ d :: w := by
      intro h
      have : Pkg00Front03.isWs 62 = true := by
        rcases List.mem_cons.mp h with h | h
        · rw [← h] at hd; exact hd
        · exact hw _ h
      exact absurd this (by decide)
    rcases List.append_eq_append_iff.mp h1 with ⟨k, h3, h4⟩ | ⟨k, h3, h4⟩
    · cases k with
      | nil => exact ⟨[], by simpa using h4.symm, by simpa using h3.symm⟩
      | cons y k =>
        simp only [List.cons_append, List.cons.injEq] at h4
        exact absurd (by rw [h3]; simp [← h4.1]) h62
    · exact ⟨k, h4, h3⟩
  obtain ⟨b', rfl, hbb⟩ := h2
  rw [List.flatMap_eq_nil_iff]
  intro r hr
  have h5 : ∃ u m, b' = u ++ m ∧ r = m ++ 62 :: rest := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨u, h3, h4⟩ := many_mem.mp hr
      rcases List.append_eq_append_iff.mp h3 with ⟨k, h6, h7⟩ | ⟨k, h6, h7⟩
      · cases k with
        | nil => exact ⟨b', [], by simp, by simpa using h7.symm⟩
        | cons y k =>
          simp only [List.cons_append, List.cons.injEq] at h7
          have := h4 62 (by rw [h6]; simp [← h7.1])
          simp at this
      · exact ⟨u, k, h6, h7⟩
    · exact hin (d :: w) b' hbb (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hd
        · exact hw c hc) _ r hr
  obtain ⟨u, m, rfl, rfl⟩ := h5
  rw [langs_nil]
  intro t v ht
  rcases List.append_eq_append_iff.mp ht with ⟨k, h6, h7⟩ | ⟨k, h6, h7⟩
  · cases k with
    | nil =>
      have := hl (d :: w ++ u) [] (by rw [hbb]; simp at h6; simp [h6]) v
      simp only [List.nil_append] at h7 this
      rw [← h7]; exact this
    | cons y k =>
      simp only [List.cons_append, List.cons.injEq] at h7
      have : (62 : Nat) ∈ langOpen := by rw [h6]; simp [← h7.1]
      simp [langOpen] at this
  · rw [h7]
    exact hl (d :: w ++ u) k (by rw [hbb, h6]; simp) v

/-- **A start tag in which no value follows `lang=`** is no match of R (sec-istypescriptsource). -/
theorem captured_none {b rest : List Nat} (hb : Closed b)
    (hl : ∀ x t, b = x ++ langOpen ++ t → ∀ v, ¬ LangValue (t ++ 62 :: rest) v) :
    captured (scriptOpen ++ b ++ 62 :: rest) = none :=
  captured_nil (fun _ _ h _ _ _ hr => tsAttrs_closed _ (h ▸ hb).right hr) hl

/-- `lang=` does not occur in a text. -/
def NoLang (s : List Nat) : Prop := ∀ x t, s ≠ x ++ langOpen ++ t

theorem NoLang.right {a b : List Nat} (h : NoLang (a ++ b)) : NoLang b := fun x t e => h (a ++ x) t (by rw [e]; simp)

/-- A code point other than `l` does not begin `lang=`. -/
theorem NoLang.cons {c : Nat} {s : List Nat} (hc : c ≠ 108) (h : NoLang s) : NoLang (c :: s) := by
  intro x t e
  cases x with
  | nil => simp [langOpen] at e; exact hc e.1
  | cons d x => simp only [List.cons_append, List.cons.injEq] at e; exact h x t e.2

/-- No value begins with U+0020 (source.ts.no-space-after-equals). -/
theorem no_space_value {t v : List Nat} (h : LangValue (32 :: t) v) : False := by
  cases h with
  | quoted hq _ _ _ h => simp only [List.cons_append, List.cons.injEq] at h; omega
  | unquoted h0 hc _ _ h =>
    cases v with
    | nil => exact h0 rfl
    | cons d v =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := hc d (by simp)
      rw [← h.1] at this; exact absurd this (by decide)

/-- **White space after `lang=`** (source.ts.no-space-after-equals): when U+0020 follows every `lang=` of a start tag, it is no match of R, also when a
    quoted value follows the space. -/
theorem captured_space {b rest : List Nat} (hb : Closed b) (hl : ∀ x t, b = x ++ langOpen ++ t → ∃ t', t = 32 :: t') :
    captured (scriptOpen ++ b ++ 62 :: rest) = none :=
  captured_none hb fun x t e v hv => by obtain ⟨t', rfl⟩ := hl x t e; exact no_space_value hv

theorem Closed.ws {w b : List Nat} (hw : ∀ c ∈ w, WhiteSpace c) (h : Closed b) : Closed (w ++ b) := by
  intro x q y e hq
  have e : w ++ b = x ++ (61 :: q :: y) := by simpa using e
  rcases List.append_eq_append_iff.mp e with ⟨k, -, h2⟩ | ⟨k, h1, h2⟩
  · exact h k q y (by simpa using h2) hq
  · cases k with
    | nil => exact h [] q y (by simpa using h2.symm) hq
    | cons c k =>
      simp only [List.cons_append, List.cons.injEq] at h2
      have := isWs_iff.mpr (hw 61 (by rw [h1, h2.1]; simp))
      exact absurd this (by decide)

theorem NoLang.ws {w b : List Nat} (hw : ∀ c ∈ w, WhiteSpace c) (h : NoLang b) : NoLang (w ++ b) := by
  induction w with
  | nil => exact h
  | cons c w ih =>
    refine (ih fun d hd => hw d (by simp [hd])).cons ?_
    rintro rfl
    exact absurd (isWs_iff.mpr (hw 108 (by simp))) (by decide)

/-- When `lang=` is neither in `a`, also not across its end, nor in `u`, it is only once in `a`, `lang=`, `u`. -/
theorem lang_once {a u x t : List Nat} (ha : NoLang (a ++ [108, 97, 110, 103])) (hu : NoLang u) (h : a ++ langOpen ++ u = x ++ langOpen ++ t) : t = u := by
  have e : a ++ (langOpen ++ u) = x ++ (langOpen ++ t) := by simpa using h
  rcases List.append_eq_append_iff.mp e with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
  · cases k with
    | nil => exact (List.append_cancel_left (as := langOpen) (by simpa using h2)).symm
    | cons c k =>
      exfalso
      simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h2
      have h3 : NoLang (97 :: 110 :: 103 :: 61 :: u) := (((hu.cons (by decide)).cons (by decide)).cons (by decide)).cons (by decide)
      exact h3 k t (by rw [h2.2]; simp [langOpen])
  · cases k with
    | nil => exact List.append_cancel_left (as := langOpen) (by simpa using h2)
    | cons c k =>
      -- `lang=` begins in `a`: the next one would begin in it after its `l`
      exfalso
      simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      rcases k with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, k⟩⟩⟩⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2 <;> try omega
      obtain ⟨rfl, rfl, rfl, rfl, h2⟩ := h2
      exact ha x (k ++ [108, 97, 110, 103]) (by rw [h1]; simp [langOpen])

end SvelteSyntax.Pkg01SourceText08
