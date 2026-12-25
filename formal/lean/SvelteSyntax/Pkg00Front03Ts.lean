/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the parse parameter [TS] and white space
  (notation.ws.in-tags: "in the start tag of a `script` element whose `lang` attribute sets [TS]").
  `isTs` is IsTypeScriptSource of sec-istypescriptsource: the regular expression R, as the lists of
  the results of its parts in the order in which RegExpBuiltinExec tries them. `ts_quoted`: white
  space of any kind and amount around the attributes of `<script ... lang="ts" ...>` leaves [TS]
  true. `ts_unquoted` and `ts_after_equals`: the two places where [TS] depends on white space.
-/
import SvelteSyntax.Pkg00Front03Meaning

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Pkg00Front01

/-- A greedy repetition of a class (sec-istypescriptsource): what may remain, longest match
    first. -/
def many (p : Nat → Bool) : List Nat → List (List Nat)
  | [] => [[]]
  | c :: s => if p c then many p s ++ [c :: s] else [c :: s]
/-- One or more code points of a class, longest match first (sec-istypescriptsource). -/
def many1 (p : Nat → Bool) : List Nat → List (List Nat)
  | [] => []
  | c :: s => if p c then many p s else []
/-- A literal (sec-istypescriptsource). -/
def eat : List Nat → List Nat → List (List Nat)
  | [], s => [s]
  | _ :: _, [] => []
  | c :: w, d :: s => if c = d then eat w s else []

/-- The class `\s` (sec-istypescriptsource, sec-white-space). -/
def isWs (c : Nat) : Bool := inRanges c wsRanges
/-- A value between two code points `q` (sec-istypescriptsource): `"[^"]*"` and `'[^']*'`. -/
def quotedValue (q : Nat) (s : List Nat) : List (List Nat) :=
  (eat [q] s).flatMap fun s => (many (· != q) s).flatMap (eat [q])
/-- `[^=>'"/]+=(?:"[^"]*"|'[^']*'|[^>\s]+)\s+` (sec-istypescriptsource). -/
def tsAttr (s : List Nat) : List (List Nat) :=
  (many1 (fun c => !([61, 62, 39, 34, 47].contains c)) s).flatMap fun s => (eat [61] s).flatMap fun s =>
    (quotedValue 34 s ++ quotedValue 39 s ++ many1 (fun c => c != 62 && !isWs c) s).flatMap
      (many1 isWs)
/-- `(?:...)*` around `tsAttr`, with at most `n` repetitions (sec-istypescriptsource); each one
    consumes something, so the length of the text is enough. -/
def tsAttrs : Nat → List Nat → List (List Nat)
  | 0, s => [s]
  | n + 1, s => (tsAttr s).flatMap (tsAttrs n) ++ [s]
/-- `([^"' >]+)` (sec-istypescriptsource): what it captures, and what remains. -/
def tsValue (s : List Nat) : List (List Nat × List Nat) :=
  (many1 (fun c => !([34, 39, 32, 62].contains c)) s).map fun r => (s.take (s.length - r.length), r)
/-- `(["'])?([^"' >]+)\1[^>]*>` (sec-istypescriptsource): the texts of the second group. -/
def tsLang (s : List Nat) : List (List Nat) :=
  let rest (q : List Nat) (s : List Nat) := (tsValue s).flatMap fun v => (eat q v.2).flatMap fun s =>
    ((many (· != 62) s).flatMap (eat [62])).map fun _ => v.1
  (match s with
    | [] => []
    | c :: s' => if c = 34 ∨ c = 39 then rest [c] s' else []) ++ rest [] s
/-- `<script`, as code points (sec-script-element). -/
def scriptOpen : List Nat := [60, 115, 99, 114, 105, 112, 116]
/-- `lang=`, as code points (sec-istypescriptsource). -/
def langOpen : List Nat := [108, 97, 110, 103, 61]
/-- The second alternative of R at the start of a text (sec-istypescriptsource): the texts of its
    second group, in the order of the attempts. -/
def tsScript (s : List Nat) : List (List Nat) :=
  (eat scriptOpen s).flatMap fun s => (many1 isWs s).flatMap fun s =>
    (many (· != 62) s ++ tsAttrs s.length s).flatMap fun s => (eat langOpen s).flatMap tsLang
/-- `[^]*?-->` (sec-istypescriptsource): what remains after the first `-->`. -/
def afterComment : List Nat → Option (List Nat)
  | [] => none
  | c :: s => if [45, 45, 62].isPrefixOf (c :: s) then some (s.drop 2) else afterComment s
/-- IsTypeScriptSource (sec-istypescriptsource): `n` bounds the number of positions tried. -/
def isTsFrom : Nat → List Nat → Bool
  | 0, _ | _, [] => false
  | n + 1, c :: s =>
    match (eat [60, 33, 45, 45] (c :: s)).head?.bind afterComment with
    | some r => isTsFrom n r
    | none => match (tsScript (c :: s)).head? with
      | some v => v == [116, 115]
      | none => isTsFrom n s
/-- **IsTypeScriptSource** (sec-istypescriptsource). -/
def isTs (s : List Nat) : Bool := isTsFrom s.length s

/-- What a repetition leaves (sec-istypescriptsource). -/
theorem many_mem {p : Nat → Bool} {r : List Nat} : ∀ {s : List Nat},
    r ∈ many p s ↔ ∃ u, s = u ++ r ∧ ∀ c ∈ u, p c = true
  | [] => by
    simp only [many, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp⟩
    · rintro ⟨u, h, -⟩; simp at h; exact h.2
  | c :: s => by
    have ih := many_mem (p := p) (r := r) (s := s)
    constructor
    · intro h
      by_cases hc : p c = true
      · simp only [many, hc, ite_true, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · obtain ⟨u, rfl, hu⟩ := ih.mp h
          exact ⟨c :: u, rfl, by simpa [hc] using hu⟩
        · exact ⟨[], rfl, by simp⟩
      · simp only [many, hc] at h
        exact ⟨[], (List.mem_singleton.mp h).symm, by simp⟩
    · rintro ⟨u, h, hu⟩
      cases u with
      | nil => simp at h; subst h; by_cases hc : p c = true <;> simp [many, hc]
      | cons d u =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have hc := hu c (by simp)
        simp only [many, hc, ite_true, List.mem_append]
        exact .inl (ih.mpr ⟨u, h, fun d hd => hu d (by simp [hd])⟩)

/-- What a repetition of one or more leaves (sec-istypescriptsource). -/
theorem many1_mem {p : Nat → Bool} {r s : List Nat} :
    r ∈ many1 p s ↔ ∃ d u, s = d :: u ++ r ∧ p d = true ∧ ∀ c ∈ u, p c = true := by
  cases s with
  | nil => simp [many1]
  | cons c s =>
    by_cases hc : p c = true
    · simp only [many1, hc, ite_true, many_mem]
      constructor
      · rintro ⟨u, rfl, hu⟩; exact ⟨c, u, rfl, hc, hu⟩
      · rintro ⟨d, u, h, -, hu⟩
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨u, h.2, hu⟩
    · simp only [many1, hc]
      constructor
      · intro h; simp at h
      · rintro ⟨d, u, h, hd, -⟩
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hd) hc

/-- What a literal leaves (sec-istypescriptsource). -/
theorem eat_mem {r : List Nat} : ∀ {w s : List Nat}, r ∈ eat w s ↔ s = w ++ r
  | [], s => by simp [eat, eq_comm]
  | c :: w, [] => by simp [eat]
  | c :: w, d :: s => by
    by_cases h : c = d
    · subst h; simp [eat, eat_mem (w := w) (s := s)]
    · simp [eat, h, Ne.symm h]

/-- Two splits of a text at the first `c` are the same (sec-istypescriptsource). -/
theorem split_at {c : Nat} : ∀ {a b x y : List Nat}, c ∉ a → c ∉ b → a ++ c :: x = b ++ c :: y →
    a = b ∧ x = y
  | [], [], _, _, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], d :: b, _, _, _, hb, h => by simp at h; simp [h.1] at hb
  | d :: a, [], _, _, ha, _, h => by simp at h; simp [h.1] at ha
  | d :: a, e :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.mem_cons, not_or] at ha hb
    obtain ⟨h1, h2⟩ := split_at ha.2 hb.2 h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- Text of a start tag without `=`, `>` and quotes (sec-script-element): white space and
    attributes without a value, such as `module`. -/
def Plain (a : List Nat) : Prop := ∀ c ∈ a, c ≠ 61 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39

/-- A part of a plain text is plain (sec-script-element). -/
theorem Plain.right {a b : List Nat} (h : Plain (a ++ b)) : Plain b :=
  fun c hc => h c (by simp [hc])

/-- White space is plain (sec-white-space). -/
theorem Plain.ws {a : List Nat} (h : ∀ c ∈ a, WhiteSpace c) : Plain a := by
  intro c hc
  have := h c hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> cases this <;> omega

/-- `\s` is the table of sec-white-space (sec-istypescriptsource). -/
theorem isWs_iff {c : Nat} : isWs c = true ↔ WhiteSpace c := inRanges_iff c

section
variable {b rest : List Nat}

/-- After the last `=` of the start tag, no attribute with a value begins
    (sec-istypescriptsource). -/
theorem tsAttr_plain (hb : Plain b) : tsAttr (b ++ 62 :: rest) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun r h => ?_
  obtain ⟨s, h1, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, h2, -⟩ := List.mem_flatMap.mp h
  rw [eat_mem] at h2
  obtain ⟨d, u, h3, hd, hu⟩ := many1_mem.mp h1
  have hu : ∀ c ∈ d :: u, c ≠ 61 ∧ c ≠ 62 := by
    intro c hc
    have : ([61, 62, 39, 34, 47].contains c) = false := by
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa using hd
      · simpa using hu c hc
    simp at this; exact ⟨this.1, this.2.1⟩
  subst h2
  rcases List.append_eq_append_iff.mp h3 with ⟨m, h4, h5⟩ | ⟨m, h4, h5⟩
  · cases m with
    | nil => simp at h5
    | cons x m =>
      simp only [List.cons_append, List.cons.injEq] at h5
      exact (hu 62 (by rw [h4]; simp [← h5.1])).2 rfl
  · cases m with
    | nil => simp at h5
    | cons x m =>
      simp only [List.cons_append, List.cons.injEq] at h5
      exact (hb 61 (by rw [h4]; simp [← h5.1])).1 rfl

/-- `lang=` does not begin after the last `=` of the start tag (sec-istypescriptsource). -/
theorem lang_plain (hb : Plain b) : ∀ s, b ++ 62 :: rest ≠ langOpen ++ s := by
  intro s h
  have h61 : (61 : Nat) ∉ b := fun h => (hb _ h).1 rfl
  rw [show langOpen ++ s = [108, 97, 110, 103] ++ 61 :: s from rfl] at h
  rcases List.append_eq_append_iff.mp h with ⟨m, h4, h5⟩ | ⟨m, h4, h5⟩
  · cases m with
    | nil => simp at h5
    | cons x m =>
      simp only [List.cons_append, List.cons.injEq] at h5
      have : (62 : Nat) ∈ [108, 97, 110, 103] := by rw [h4]; simp [← h5.1]
      simp at this
  · cases m with
    | nil => simp at h5
    | cons x m =>
      simp only [List.cons_append, List.cons.injEq] at h5
      exact h61 (by rw [h4]; simp [← h5.1])

/-- The text `"ts"` or `'ts'` (sec-istypescriptsource). -/
def tsQuoted (q : Nat) : List Nat := [q, 116, 115, q]

/-- What follows an attribute that ends with the value of `lang` (sec-istypescriptsource): only
    code points of the start tag after it. -/
theorem tsAttr_lang {q : Nat} (hq : q = 34 ∨ q = 39) {a : List Nat} (ha : Plain a) (hb : Plain b)
    {r : List Nat} (h : r ∈ tsAttr (a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)) :
    ∃ b', Plain b' ∧ r = b' ++ 62 :: rest := by
  obtain ⟨s, h1, k1⟩ := List.mem_flatMap.mp h
  obtain ⟨t, h2, k2⟩ := List.mem_flatMap.mp k1
  rw [eat_mem] at h2
  subst h2
  clear h k1
  obtain ⟨d, u, h3, hd, hu⟩ := many1_mem.mp h1
  have hu : 61 ∉ d :: u := by
    intro hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp at hd
    · simpa using hu 61 hc
  have ha' : (61 : Nat) ∉ a ++ [108, 97, 110, 103] := by
    simp only [List.mem_append, not_or]; exact ⟨fun h => (ha _ h).1 rfl, by simp⟩
  have := (split_at ha' hu (x := tsQuoted q ++ b ++ 62 :: rest) (y := t) (by
    simpa [langOpen] using h3)).2
  subst this
  obtain ⟨v, h4, h5⟩ := List.mem_flatMap.mp k2
  obtain ⟨d', w, h6, hd', hw⟩ := many1_mem.mp h5
  -- what remains after the value, in each of the three alternatives
  have hv : ∃ m, tsQuoted q ++ b ++ 62 :: rest = m ++ v ∧ 62 ∉ m ∧ m ≠ [] := by
    simp only [List.mem_append] at h4
    have quoted : ∀ p, (p = 34 ∨ p = 39) → v ∈ quotedValue p (tsQuoted q ++ b ++ 62 :: rest) →
        ∃ m, tsQuoted q ++ b ++ 62 :: rest = m ++ v ∧ 62 ∉ m ∧ m ≠ [] := by
      intro p hp hv
      obtain ⟨x, h7, hv'⟩ := List.mem_flatMap.mp hv
      obtain ⟨y, h8, hy⟩ := List.mem_flatMap.mp hv'
      rw [eat_mem] at h7 hy
      clear hv hv'
      obtain ⟨z, h9, hz⟩ := many_mem.mp h8
      have hpq : q = p ∧ x = [116, 115, q] ++ b ++ 62 :: rest := by
        simp [tsQuoted] at h7; exact ⟨h7.1, by simp [h7.2]⟩
      obtain ⟨rfl, rfl⟩ := hpq
      subst hy
      have hzq : q ∉ z := fun hm => by simpa using hz q hm
      have := split_at (a := [116, 115]) (b := z) (c := q) (x := b ++ 62 :: rest) (y := v)
        (by rcases hq with rfl | rfl <;> simp) hzq (by simpa using h9)
      obtain ⟨-, rfl⟩ := this
      exact ⟨tsQuoted q, by simp, by rcases hq with rfl | rfl <;> simp [tsQuoted], by simp [tsQuoted]⟩
    rcases h4 with (h4 | h4) | h4
    · exact quoted 34 (.inl rfl) h4
    · exact quoted 39 (.inr rfl) h4
    · obtain ⟨x, y, h7, hx, hy⟩ := many1_mem.mp h4
      refine ⟨x :: y, h7, ?_, by simp⟩
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp at hx
      · simpa using hy 62 hm
  obtain ⟨m, h7, hm, hm0⟩ := hv
  subst h6
  have hws : ∀ c ∈ d' :: w, WhiteSpace c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact isWs_iff.mp hd'
    · exact isWs_iff.mp (hw c hc)
  have h62 : (62 : Nat) ∉ m ++ (d' :: w) := by
    simp only [List.mem_append, not_or]; exact ⟨hm, fun h => (Plain.ws hws _ h).2.1 rfl⟩
  -- the white space is after the value, so what remains is a part of `b`
  have h8 : tsQuoted q ++ (b ++ 62 :: rest) = (m ++ (d' :: w)) ++ r := by simpa using h7
  rcases List.append_eq_append_iff.mp h8 with ⟨k, h9, h10⟩ | ⟨k, h9, h10⟩
  · rcases List.append_eq_append_iff.mp h10 with ⟨l, h11, h12⟩ | ⟨l, h11, h12⟩
    · cases l with
      | nil => exact ⟨[], by simp [Plain], by simpa using h12.symm⟩
      | cons x l =>
        simp only [List.cons_append, List.cons.injEq] at h12
        exact absurd (by rw [h9, h11]; simp [← h12.1]) h62
    · exact ⟨l, (h11 ▸ hb).right, h12⟩
  · -- the white space would be inside the quotes
    have : d' ∈ tsQuoted q := by rw [h9]; simp
    have hd := hws d' (by simp)
    exfalso
    simp only [tsQuoted, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases hq with rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl <;> cases hd <;> omega

/-- The start tag before `lang=` (sec-istypescriptsource): the only place at which R finds `lang=`
    is that of the attribute. -/
theorem ts_prefix {q : Nat} (hq : q = 34 ∨ q = 39) {a : List Nat} (ha : Plain a) (hb : Plain b)
    {n : Nat} {r t : List Nat}
    (h : r ∈ many (· != 62) (a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest) ++
      tsAttrs n (a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)) (hr : r = langOpen ++ t) :
    t = tsQuoted q ++ b ++ 62 :: rest := by
  -- in what the first alternative leaves, nothing with `>` was skipped
  have key : ∀ u, 62 ∉ u → a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest = u ++ (langOpen ++ t) →
      t = tsQuoted q ++ b ++ 62 :: rest := by
    intro u hu hs
    have hs : a ++ (langOpen ++ tsQuoted q ++ b ++ 62 :: rest) = u ++ (langOpen ++ t) := by
      simpa using hs
    rcases List.append_eq_append_iff.mp hs with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · match k, h1, h2 with
      | [], _, h2 => simpa [langOpen] using h2.symm
      | [x1], _, h2 => simp [langOpen] at h2
      | [x1, x2], _, h2 => simp [langOpen] at h2
      | [x1, x2, x3], _, h2 => simp [langOpen] at h2
      | [x1, x2, x3, x4], _, h2 => simp [langOpen] at h2
      | [x1, x2, x3, x4, x5], _, h2 =>
        rcases hq with rfl | rfl <;> simp [langOpen, tsQuoted] at h2
      | [x1, x2, x3, x4, x5, x6], _, h2 => simp [langOpen, tsQuoted] at h2
      | [x1, x2, x3, x4, x5, x6, x7], _, h2 => simp [langOpen, tsQuoted] at h2
      | [x1, x2, x3, x4, x5, x6, x7, x8], _, h2 =>
        rcases hq with rfl | rfl <;> simp [langOpen, tsQuoted] at h2
      | x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: k, h1, h2 =>
        exfalso
        simp only [langOpen, tsQuoted, List.cons_append, List.nil_append, List.cons.injEq] at h2
        obtain ⟨-, -, -, -, -, -, -, -, -, h2⟩ := h2
        have hk : 62 ∉ k := fun h => hu (by rw [h1]; simp [h])
        rcases List.append_eq_append_iff.mp h2 with ⟨l, h3, h4⟩ | ⟨l, h3, h4⟩
        · cases l with
          | nil => simp at h4
          | cons y l =>
            simp only [List.cons_append, List.cons.injEq] at h4
            exact hk (by rw [h3]; simp [← h4.1])
        · exact lang_plain (h3 ▸ hb).right t (by simpa [langOpen] using h4.symm)
    · have hk : Plain k := (h1 ▸ ha).right
      match k, hk, h2 with
      | [], _, h2 => simpa [langOpen] using h2
      | [x1], _, h2 => simp [langOpen] at h2
      | [x1, x2], _, h2 => simp [langOpen] at h2
      | [x1, x2, x3], _, h2 => simp [langOpen] at h2
      | [x1, x2, x3, x4], _, h2 => simp [langOpen] at h2
      | x1 :: x2 :: x3 :: x4 :: x5 :: k, hk, h2 =>
        exfalso
        simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h2
        exact (hk x5 (by simp)).1 h2.2.2.2.2.1.symm
  subst hr
  rcases List.mem_append.mp h with h | h
  · obtain ⟨u, h1, h2⟩ := many_mem.mp h
    exact key u (fun h => by simpa using h2 62 h) h1
  · cases n with
    | zero =>
      simp only [tsAttrs, List.mem_singleton] at h
      exact key [] (by simp) h.symm
    | succ n =>
      simp only [tsAttrs, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨s, h1, h2⟩ := List.mem_flatMap.mp h
        obtain ⟨b', hb', rfl⟩ := tsAttr_lang hq ha hb h1
        have : tsAttrs n (b' ++ 62 :: rest) = [b' ++ 62 :: rest] := by
          cases n with
          | zero => rfl
          | succ n => simp [tsAttrs, tsAttr_plain hb']
        rw [this, List.mem_singleton] at h2
        exact absurd h2.symm (lang_plain hb' t)
      · exact key [] (by simp) h.symm

/-- The value of the attribute (sec-istypescriptsource): the second group of R is `ts`. -/
theorem tsLang_quoted {q : Nat} (hq : q = 34 ∨ q = 39) (hb : Plain b) :
    (∀ v ∈ tsLang (tsQuoted q ++ b ++ 62 :: rest), v = [116, 115]) ∧
      [116, 115] ∈ tsLang (tsQuoted q ++ b ++ 62 :: rest) := by
  have hbq : ∀ {c}, c ∈ b → c ≠ 62 := fun h => (hb _ h).2.1
  have hv : tsValue ([116, 115, q] ++ b ++ 62 :: rest) =
      [([116, 115], q :: (b ++ 62 :: rest)), ([116], 115 :: q :: (b ++ 62 :: rest))] := by
    have h2 : ∀ n : Nat, n + 1 + 1 + 1 - (n + 1) = 2 := by omega
    have h1 : ∀ n : Nat, n + 1 + 1 + 1 - (n + 1 + 1) = 1 := by omega
    rcases hq with rfl | rfl <;> simp [tsValue, many1, many, h1, h2]
  have h0 : tsValue (q :: ([116, 115, q] ++ b ++ 62 :: rest)) = [] := by
    rcases hq with rfl | rfl <;> simp [tsValue, many1]
  have e : tsQuoted q ++ b ++ 62 :: rest = q :: ([116, 115, q] ++ b ++ 62 :: rest) := by
    simp [tsQuoted]
  have he : eat [q] (115 :: q :: (b ++ 62 :: rest)) = [] := by
    rcases hq with rfl | rfl <;> simp [eat]
  have he' : eat [q] (q :: (b ++ 62 :: rest)) = [b ++ 62 :: rest] := by simp [eat]
  rw [e]
  unfold tsLang
  simp only [h0, List.flatMap_nil, List.append_nil, hq, ite_true]
  rw [hv]
  simp only [List.flatMap_cons, List.flatMap_nil, he, he', List.append_nil, List.mem_map,
    List.mem_flatMap]
  refine ⟨fun v ⟨_, _, h⟩ => h.symm, rest, ⟨62 :: rest, ?_, by simp [eat]⟩, trivial⟩
  exact many_mem.mpr ⟨b, rfl, fun c hc => by simpa using hbq hc⟩

end

/-- **White space does not change [TS] of a script whose `lang` attribute sets it**
    (notation.ws.in-tags, notation.ws.line-terminators-in-tags): when the first `<` of the text
    begins `<script`, any white space `w`, and `lang="ts"` or `lang='ts'` between any white space
    and attributes without a value (`a`, `b`), IsTypeScriptSource is true. -/
theorem ts_quoted {pre w a b rest : List Nat} {q : Nat} (hq : q = 34 ∨ q = 39) (hpre : 60 ∉ pre)
    (hw : w ≠ []) (hws : ∀ c ∈ w, WhiteSpace c) (ha : Plain a) (hb : Plain b) :
    isTs (pre ++ scriptOpen ++ w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest) = true := by
  have all : ∀ v ∈ tsScript (scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)),
      v = [116, 115] := by
    intro v h
    obtain ⟨s, h1, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s2, h2, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s3, h3, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s4, h4, h⟩ := List.mem_flatMap.mp h
    rw [eat_mem] at h1 h4
    have h1 := List.append_cancel_left h1
    subst h1
    obtain ⟨d, u, h5, hd, hu⟩ := many1_mem.mp h2
    have hdu : ∀ c ∈ d :: u, WhiteSpace c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isWs_iff.mp hd
      · exact isWs_iff.mp (hu c hc)
    have : ∃ a', Plain a' ∧ s2 = a' ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest := by
      have h5 : (w ++ a) ++ (langOpen ++ tsQuoted q ++ b ++ 62 :: rest) = (d :: u) ++ s2 := by
        simpa using h5
      rcases List.append_eq_append_iff.mp h5 with ⟨k, h6, h7⟩ | ⟨k, h6, h7⟩
      · cases k with
        | nil => exact ⟨[], by simp [Plain], by simpa using h7.symm⟩
        | cons x k =>
          simp only [langOpen, List.cons_append, List.cons.injEq] at h7
          have := hdu x (by rw [h6]; simp)
          rw [← h7.1] at this
          exfalso; cases this <;> omega
      · refine ⟨k, ?_, by simpa using h7⟩
        have : Plain (w ++ a) := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact Plain.ws hws c hc
          · exact ha c hc
        exact (h6 ▸ this).right
    obtain ⟨a', ha', rfl⟩ := this
    have := ts_prefix hq ha' hb h3 h4
    subst this
    exact (tsLang_quoted hq hb).1 v h
  have some : [116, 115] ∈
      tsScript (scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)) := by
    obtain ⟨d, u, rfl⟩ := List.exists_cons_of_ne_nil hw
    refine List.mem_flatMap.mpr ⟨_, eat_mem.mpr rfl, List.mem_flatMap.mpr
      ⟨a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest, many1_mem.mpr ⟨d, u, by simp,
        isWs_iff.mpr (hws d (by simp)), fun c hc => isWs_iff.mpr (hws c (by simp [hc]))⟩,
      List.mem_flatMap.mpr ⟨langOpen ++ (tsQuoted q ++ b ++ 62 :: rest), List.mem_append.mpr (.inl
        (many_mem.mpr ⟨a, by simp, fun c hc => by simpa using (ha c hc).2.1⟩)),
      List.mem_flatMap.mpr ⟨_, eat_mem.mpr rfl, (tsLang_quoted hq hb).2⟩⟩⟩⟩
  have first : (tsScript (scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest))).head?
      = Option.some [116, 115] := by
    cases hl : tsScript (scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)) with
    | nil => rw [hl] at some; cases some
    | cons v l => rw [all v (by rw [hl]; simp)]; rfl
  have go : ∀ (pre : List Nat), 60 ∉ pre → ∀ n, pre.length < n → isTsFrom n
      (pre ++ (scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest))) = true := by
    intro pre
    induction pre with
    | nil =>
      intro _ n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      rw [show scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest) = 60 :: (115 ::
        ([99, 114, 105, 112, 116] ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)))
        from rfl] at first
      rw [show scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest) = 60 :: (115 ::
        ([99, 114, 105, 112, 116] ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest)))
        from rfl, List.nil_append]
      unfold isTsFrom
      rw [first]
      simp [eat]
    | cons c pre ih =>
      intro hp n hn
      simp only [List.mem_cons, not_or] at hp
      cases n with
      | zero => simp at hn
      | succ n =>
        have hs : ∀ s, tsScript (c :: s) = [] := by
          intro s; simp [tsScript, scriptOpen, eat, hp.1]
        simp only [List.cons_append, isTsFrom, hs, eat, hp.1, ite_false, List.head?_nil,
          Option.bind_none]
        exact ih hp.2 n (by simpa using hn)
  have := go pre hpre
    (pre ++ (scriptOpen ++ (w ++ a ++ langOpen ++ tsQuoted q ++ b ++ 62 :: rest))).length
    (by simp [scriptOpen])
  simpa [isTs] using this

/-- **An unquoted `lang=ts` sets [TS] only when `>` or U+0020 follows it** (sec-istypescriptsource):
    the last class of R excludes no other white space, so `<script lang=ts⏎>` does not set it,
    although `_` matches the line feed. The two start tags have the same skeleton, but not the same
    [TS]: the hypothesis `ts` of `Inputs` is needed. -/
theorem ts_unquoted :
    isTs (stringToCps "<script lang=ts>") = true ∧ isTs (stringToCps "<script lang=ts >") = true ∧
    isTs (stringToCps "<script lang=ts module>") = true ∧
    ([9, 10, 11, 12, 13, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007,
      0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF].all fun c =>
        !isTs (stringToCps "<script lang=ts" ++ c :: stringToCps ">")) = true := by
  decide +kernel

/-- **White space after `lang=` makes [TS] false** (source.ts.no-space-after-equals), although `_`
    matches it: the presence of white space there changes [TS]. -/
theorem ts_after_equals : isTs (stringToCps "<script lang=\"ts\">") = true ∧
    isTs (stringToCps "<script lang= \"ts\">") = false := by
  decide +kernel

/-- Other attributes with values, comments and more than one script (sec-istypescriptsource). -/
theorem ts_examples :
    ([9, 10, 13, 0x20, 0xA0, 0x2028, 0x2029, 0x3000, 0xFEFF].all fun c =>
      isTs (stringToCps "<script" ++ [c] ++ stringToCps "generics=\"T extends { a: 'b' }\"" ++ [c] ++
        stringToCps "lang='ts'" ++ [c] ++ stringToCps "a=\"b\"" ++ [c] ++ stringToCps ">")) = true ∧
    isTs (stringToCps "<!-- <script lang=\"ts\"> --><script lang=\"js\"></script>") = false ∧
    isTs (stringToCps "<!-- <script lang=\"js\"> --><p>a</p><script lang=\"ts\"></script>") = true ∧
    isTs (stringToCps "<script lang=\"js\"></script><script module lang=\"ts\"></script>") = false ∧
    isTs (stringToCps "<SCRIPT lang=\"ts\"></SCRIPT>") = false := by
  decide +kernel

end SvelteSyntax.Pkg00Front03
