/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: ParseTransitionCss (sec-parsetransitioncss) reads back
  every list of declarations, and the value of a keyframe effect between and at its keyframes.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (natF)
open SvelteRender.Pkg21StdlibMotion03 (isWs)

/-! ## Texts of declarations (transition.run.css-parse) -/

theorem splitAt_ne (c : Char) : ∀ l : List Char, splitAt c l ≠ []
  | [] => by simp [splitAt]
  | x :: xs => by
    unfold splitAt
    split
    · simp
    · split <;> simp

theorem splitAt_cons {c x : Char} {xs p : List Char} {ps : List (List Char)} (h : x ≠ c) (hs : splitAt c xs = p :: ps) :
    splitAt c (x :: xs) = (x :: p) :: ps := by
  rw [splitAt, ite_eq_right h, hs]

/-- A text without the character is one part. -/
theorem splitAt_one {c : Char} : ∀ {a : List Char}, c ∉ a → splitAt c a = [a]
  | [], _ => rfl
  | x :: a, h => by
    simp only [List.mem_cons, _root_.not_or] at h
    exact splitAt_cons (Ne.symm h.1) (splitAt_one h.2)

/-- The first part ends at the first occurrence of the character. -/
theorem splitAt_first {c : Char} (b : List Char) : ∀ {a : List Char}, c ∉ a → splitAt c (a ++ c :: b) = a :: splitAt c b
  | [], _ => by simp [splitAt]
  | x :: a, h => by
    simp only [List.mem_cons, _root_.not_or] at h
    exact splitAt_cons (Ne.symm h.1) (splitAt_first b h.2)

theorem cut_none {c : Char} : ∀ {a : List Char}, c ∉ a → cut c a = (a, none)
  | [], _ => rfl
  | x :: a, h => by
    simp only [List.mem_cons, _root_.not_or] at h
    rw [cut, ite_eq_right (Ne.symm h.1), cut_none h.2]

theorem cut_some {c : Char} (b : List Char) : ∀ {a : List Char}, c ∉ a → cut c (a ++ c :: b) = (a, some b)
  | [], _ => by simp [cut]
  | x :: a, h => by
    simp only [List.mem_cons, _root_.not_or] at h
    rw [List.cons_append, cut, ite_eq_right (Ne.symm h.1), cut_some b h.2]

/-- White space. -/
def White (w : List Char) : Prop := ∀ c ∈ w, isWs c = true
/-- The text has no white space at its ends. -/
def Trimmed (s : List Char) : Prop := (∀ c, s.head? = some c → isWs c = false) ∧ ∀ c, s.getLast? = some c → isWs c = false

theorem dropWhile_head {s : List Char} (h : ∀ c, s.head? = some c → isWs c = false) (r : List Char) (hs : s ≠ []) :
    (s ++ r).dropWhile isWs = s ++ r := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp [h x rfl]

theorem dropWhile_white {w : List Char} (h : White w) : w.dropWhile isWs = [] := by
  have := List.dropWhile_append_of_pos (l₂ := []) h
  simpa using this

/-- White space around a trimmed text is removed. -/
theorem trim_pad {w s w' : List Char} (h : White w) (hs : Trimmed s) (h' : White w') : trim (w ++ s ++ w') = s := by
  unfold trim
  rw [List.append_assoc, List.dropWhile_append_of_pos h]
  by_cases e : s = []
  · subst e; simp [dropWhile_white h']
  · rw [dropWhile_head hs.1 w' e, List.reverse_append,
      List.dropWhile_append_of_pos (fun c hc => h' c (List.mem_reverse.mp hc))]
    have := dropWhile_head (s := s.reverse) (by simpa using hs.2) [] (by simpa using e)
    rw [List.append_nil] at this
    rw [this, List.reverse_reverse]

/-- A declaration `name: value` with white space around the name and around the value. -/
structure Decl where
  w1 : List Char
  name : List Char
  w2 : List Char
  w3 : List Char
  value : List Char
  w4 : List Char

/-- The text of a declaration. -/
def Decl.text (d : Decl) : List Char := (d.w1 ++ d.name ++ d.w2) ++ ':' :: (d.w3 ++ d.value ++ d.w4)

/-- A declaration of the form `property: value`: the name is not empty, and neither the name nor the value has a `:` or a
    `;` (the result for a value with `:` is implementation-defined). -/
structure Decl.Ok (d : Decl) : Prop where
  s1 : White d.w1
  s2 : White d.w2
  s3 : White d.w3
  s4 : White d.w4
  ne : d.name ≠ []
  tn : Trimmed d.name
  tv : Trimmed d.value
  cn : ∀ c ∈ d.name, c ≠ ':' ∧ c ≠ ';'
  cv : ∀ c ∈ d.value, c ≠ ':' ∧ c ≠ ';'

/-- The text of declarations separated by `;`. -/
def declsText : List Decl → List Char
  | [] => []
  | [d] => d.text
  | d :: ds => d.text ++ ';' :: declsText ds

/-- The mapping that declarations set: a later declaration of a property replaces an earlier one. -/
def setAll (kf : Keyframe) (ds : List Decl) : Keyframe :=
  ds.foldl (fun kf d => setProp kf (String.ofList d.name) (String.ofList d.value)) kf

/-- What may follow the declarations: nothing, or an empty declaration (a part without `:`) and any text. -/
def Rest (r : List Char) : Prop :=
  r = [] ∨ ∃ e q, r = ';' :: (e ++ q) ∧ (∀ c ∈ e, c ≠ ':' ∧ c ≠ ';') ∧ (q = [] ∨ ∃ q', q = ';' :: q')

theorem white_not {w : List Char} (h : White w) {c : Char} (hc : isWs c = false) : c ∉ w := by
  intro hm; rw [h c hm] at hc; cases hc

theorem text_semi {d : Decl} (h : d.Ok) : ';' ∉ d.text := by
  have hs : isWs ';' = false := by decide
  have h1 := white_not h.s1 hs; have h2 := white_not h.s2 hs; have h3 := white_not h.s3 hs; have h4 := white_not h.s4 hs
  have h5 : ';' ∉ d.name := fun hm => (h.cn _ hm).2 rfl
  have h6 : ';' ∉ d.value := fun hm => (h.cv _ hm).2 rfl
  simp [Decl.text, h1, h2, h3, h4, h5, h6]

theorem parse_text {d : Decl} (h : d.Ok) (kf : Keyframe) (ps : List (List Char)) :
    parseParts kf (d.text :: ps) = parseParts (setProp kf (String.ofList d.name) (String.ofList d.value)) ps := by
  have hs : isWs ':' = false := by decide
  have h1 := white_not h.s1 hs; have h2 := white_not h.s2 hs
  have h5 : ':' ∉ d.name := fun hm => (h.cn _ hm).1 rfl
  have hc : ':' ∉ d.w1 ++ d.name ++ d.w2 := by simp [h1, h2, h5]
  have hne : d.w1 ++ d.name ++ d.w2 ≠ [] := by simp [h.ne]
  rw [parseParts, Decl.text, cut_some _ hc]
  generalize hx : d.w1 ++ d.name ++ d.w2 = x at hne
  cases x with
  | nil => exact absurd rfl hne
  | cons c cs =>
    dsimp only
    rw [← hx, trim_pad h.s1 h.tn h.s2, trim_pad h.s3 h.tv h.s4]

/-- An empty declaration ends the list. -/
theorem parse_empty {e : List Char} (h : ':' ∉ e) (kf : Keyframe) (ps : List (List Char)) : parseParts kf (e :: ps) = kf := by
  rw [parseParts, cut_none h]
  cases e <;> rfl

theorem parse_rest {r : List Char} (hr : Rest r) (kf : Keyframe) :
    ∃ ps, splitAt ';' (';' :: r.tail) = [] :: ps ∧ (r = [] ∨ (r = ';' :: r.tail ∧ parseParts kf (splitAt ';' r.tail) = kf)) := by
  refine ⟨splitAt ';' r.tail, by simp [splitAt], ?_⟩
  rcases hr with rfl | ⟨e, q, rfl, he, hq⟩
  · exact .inl rfl
  · right
    refine ⟨rfl, ?_⟩
    have h1 : ';' ∉ e := fun h => (he _ h).2 rfl
    have h2 : ':' ∉ e := fun h => (he _ h).1 rfl
    simp only [List.tail_cons]
    rcases hq with rfl | ⟨q', rfl⟩
    · rw [List.append_nil, splitAt_one h1]; exact parse_empty h2 _ _
    · rw [splitAt_first _ h1]; exact parse_empty h2 _ _

theorem parse_decls_from : ∀ (ds : List Decl) (kf : Keyframe) {r : List Char}, ds ≠ [] → (∀ d ∈ ds, d.Ok) → Rest r →
    parseParts kf (splitAt ';' (declsText ds ++ r)) = setAll kf ds
  | [], _, _, h, _, _ => absurd rfl h
  | [d], kf, r, _, h, hr => by
    have hd := h d (by simp)
    simp only [declsText, setAll, List.foldl_cons, List.foldl_nil]
    obtain ⟨-, -, hr⟩ := parse_rest hr (setProp kf (String.ofList d.name) (String.ofList d.value))
    rcases hr with rfl | ⟨hr, hp⟩
    · rw [List.append_nil, splitAt_one (text_semi hd), parse_text hd]; rfl
    · rw [hr, splitAt_first _ (text_semi hd), parse_text hd]; exact hp
  | d :: d' :: ds, kf, r, _, h, hr => by
    have hd := h d (by simp)
    have ih := parse_decls_from (d' :: ds) (setProp kf (String.ofList d.name) (String.ofList d.value)) (by simp)
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) hr
    rw [declsText, List.append_assoc, List.cons_append, splitAt_first _ (text_semi hd), parse_text hd, ih]
    · rfl
    · simp

/-- **ParseTransitionCss reads the declarations of a text** (transition.run.css-parse): for any declarations
    `property: value` separated by `;`, with any white space around the names and the values, the keyframe maps
    each property to its value; what follows an empty declaration, such as the empty text after a trailing `;`, is
    ignored (`Rest`). -/
theorem parse_decls (ds : List Decl) (h : ∀ d ∈ ds, d.Ok) {r : List Char} (hr : Rest r) :
    parseTransitionCss (String.ofList (declsText ds ++ r)) = setAll [] ds := by
  unfold parseTransitionCss
  rw [String.toList_ofList]
  by_cases e : ds = []
  · subst e
    simp only [declsText, List.nil_append]
    rcases hr with rfl | ⟨e, q, rfl, -, -⟩
    · rfl
    · rw [splitAt, ite_eq_left rfl]; exact parse_empty (by simp) _ _
  · exact parse_decls_from ds [] e h hr

theorem lookup_map {n v m : String} : ∀ kf : Keyframe,
    (kf.map (fun d => if d.1 == n then (n, v) else d)).lookup m =
      if m = n then (if kf.any (fun d => d.1 == n) then some v else none) else kf.lookup m
  | [] => by simp
  | (a, b) :: kf => by
    simp only [List.map_cons, List.any_cons]
    have ih := lookup_map (n := n) (v := v) (m := m) kf
    by_cases ha : a = n
    · subst ha
      by_cases hm : m = a
      · subst hm; simp
      · have : (m == a) = false := by simpa using hm
        simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons, this, ih, hm]
    · have h1 : (a == n) = false := by simpa using ha
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, ih, Bool.false_or]
      by_cases hm : m = n
      · subst hm
        have : (m == a) = false := by simpa using (Ne.symm ha)
        simp [this]
      · simp [hm]

theorem lookup_none_of {n : String} : ∀ kf : Keyframe, kf.any (fun d => d.1 == n) = false → kf.lookup n = none
  | [], _ => rfl
  | (a, b) :: kf, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have : (n == a) = false := by
      have := h.1; simp at this ⊢; exact Ne.symm this
    rw [List.lookup_cons, this]; exact lookup_none_of kf h.2

/-- Setting a property changes this property and no other one. -/
theorem lookup_setProp (kf : Keyframe) (n v m : String) :
    (setProp kf n v).lookup m = if m = n then some v else kf.lookup m := by
  unfold setProp
  split
  · rename_i h; rw [lookup_map, h]; simp
  · rename_i h
    have h : kf.any (fun d => d.1 == n) = false := by
      cases e : kf.any (fun d => d.1 == n) with
      | false => rfl
      | true => exact absurd e h
    rw [List.lookup_append]
    by_cases hm : m = n
    · subst hm; rw [lookup_none_of kf h]; simp
    · have : (m == n) = false := by simpa using hm
      simp [List.lookup_cons, this, hm]

theorem lookup_setAll (m : String) : ∀ (ds : List Decl) (kf : Keyframe), (setAll kf ds).lookup m =
    ((ds.reverse.find? (fun d => String.ofList d.name == m)).map (fun d => String.ofList d.value)).or (kf.lookup m)
  | [], kf => by simp [setAll]
  | d :: ds, kf => by
    have ih := lookup_setAll m ds (setProp kf (String.ofList d.name) (String.ofList d.value))
    rw [show setAll kf (d :: ds) = setAll (setProp kf (String.ofList d.name) (String.ofList d.value)) ds from rfl, ih,
      lookup_setProp, List.reverse_cons, List.find?_append]
    cases ds.reverse.find? (fun d => String.ofList d.name == m) with
    | some x => simp
    | none =>
      by_cases hm : m = String.ofList d.name
      · subst hm; simp
      · have : (String.ofList d.name == m) = false := by simpa using (Ne.symm hm)
        simp [this, hm]

/-- **Each declaration sets its property to its value** (transition.run.css-parse): in the keyframe that
    ParseTransitionCss gives for a text of declarations, a property has the value of its last declaration, and a
    property without a declaration has none. -/
theorem parse_lookup (ds : List Decl) (h : ∀ d ∈ ds, d.Ok) {r : List Char} (hr : Rest r) (p : String) :
    (parseTransitionCss (String.ofList (declsText ds ++ r))).lookup p =
      (ds.reverse.find? (fun d => String.ofList d.name == p)).map (fun d => String.ofList d.value) := by
  rw [parse_decls ds h hr, lookup_setAll]; simp

/-! ## The value of a keyframe effect -/

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

theorem natF_lt {a b : Nat} (h : a < b) : (natF a : F) < natF b := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [natF]
    by_cases e : a = b
    · subst e; grind
    · have := ih (by omega); grind

theorem natF_le {a b : Nat} (h : a ≤ b) : (natF a : F) ≤ natF b := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · have := natF_lt (F := F) h; grind
  · subst h; exact Std.le_refl _

variable (H : Host F)

/-- The positions of the points of `points p i kfs`. -/
theorem points_pos (p : String) : ∀ (kfs : List Keyframe) (i : Nat), ∀ d ∈ points p i kfs, i ≤ d.1 ∧ d.1 < i + kfs.length
  | [], _, _, h => by simp [points] at h
  | kf :: kfs, i, d, h => by
    unfold points at h
    simp only [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with h | h
      · subst h; dsimp only; omega
      · have := points_pos p kfs (i + 1) d h; omega
    · have := points_pos p kfs (i + 1) d h; omega

theorem points_append (p : String) : ∀ (a b : List Keyframe) (i : Nat), points p i (a ++ b) = points p i a ++ points p (i + a.length) b
  | [], b, i => by simp [points]
  | kf :: a, b, i => by
    rw [List.cons_append, points, points, points_append p a b (i + 1)]
    have : i + 1 + a.length = i + (kf :: a).length := by simp; omega
    rw [this]
    split <;> simp

/-- Points before the position `y` are passed. -/
theorem between_skip (p : String) (y : F) : ∀ (l : List (Nat × Option String)) (i : Nat) (a : Option String) (j : Nat)
    (b : Option String) (rest : List (Nat × Option String)), (∀ d ∈ l, natF d.1 ≤ y) → natF j ≤ y →
    between H p y i a (l ++ (j, b) :: rest) = between H p y j b rest
  | [], i, a, j, b, rest, _, hj => by
    rw [List.nil_append, between, ite_eq_right (by grind)]
  | (k, c) :: l, i, a, j, b, rest, h, hj => by
    have hk := h (k, c) (by simp)
    rw [List.cons_append, between, ite_eq_right (by grind)]
    exact between_skip p y l k c j b rest (fun d hd => h d (List.mem_cons_of_mem _ hd)) hj

/-- The value when the point `k` is the last one at or before the position `y` and `(k', b)`, if any, is the next. -/
theorem keyframeValue_from {p : String} {kfs : List Keyframe} {k : Nat} {a : String} {y : F} {A B : List Keyframe} {kf : Keyframe}
    (hk : kfs = A ++ kf :: B) (hl : A.length = k) (ha : kf.lookup p = some a) (hy : natF k ≤ y) :
    keyframeValue H p kfs (y / natF (kfs.length - 1)) =
      between H p (y / natF (kfs.length - 1) * natF (kfs.length - 1)) k (some a) ((points p (k + 1) B).map (fun d => (d.1, some d.2)) ++
        (if ((points p 0 kfs).getLast?.map (·.1)) = some (kfs.length - 1) then [] else [(kfs.length - 1, none)])) ∨
      natF (F := F) (kfs.length - 1) = 0 := by
  by_cases hn : natF (F := F) (kfs.length - 1) = 0
  · exact .inr hn
  left
  have hy' : y / natF (kfs.length - 1) * natF (kfs.length - 1) = y := by grind
  have hp : points p 0 kfs = points p 0 A ++ (k, a) :: points p (k + 1) B := by
    rw [hk, points_append, points, ha, Nat.zero_add, hl]
  have hpos : ∀ d ∈ points p 0 A, (natF d.1 : F) ≤ y := by
    intro d hd
    have := points_pos p A 0 d hd
    exact Std.le_trans (natF_le (by omega)) hy
  unfold keyframeValue
  dsimp only
  generalize hE : (if ((points p 0 kfs).getLast?.map (·.1)) = some (kfs.length - 1) then ([] : List (Nat × Option String)) else [(kfs.length - 1, none)]) = E
  rw [hp] at hE ⊢
  rw [hy']
  cases hA : points p 0 A with
  | nil =>
    rw [hA] at hE
    simp only [List.nil_append] at hE ⊢
    rw [hE]
    split
    · rename_i h0; rw [h0]
    · have := between_skip H p y [] 0 none k (some a) ((points p (k + 1) B).map (fun d => (d.1, some d.2)) ++ E) (by simp) hy
      simpa using this
  | cons d A' =>
    obtain ⟨i, v⟩ := d
    rw [hA] at hpos hE
    simp only [List.cons_append] at hE ⊢
    rw [hE]
    have h1 : ∀ d ∈ A'.map (fun d => (d.1, some d.2)), (natF d.1 : F) ≤ y := by
      intro d hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      exact hpos d' (List.mem_cons_of_mem _ hd')
    have h2 := hpos (i, v) (by simp)
    split
    · have := between_skip H p y (A'.map (fun d => (d.1, some d.2))) 0 (some v) k (some a)
        ((points p (k + 1) B).map (fun d => (d.1, some d.2)) ++ E) h1 hy
      simpa using this
    · have := between_skip H p y ((i, some v) :: A'.map (fun d => (d.1, some d.2))) 0 none k (some a)
        ((points p (k + 1) B).map (fun d => (d.1, some d.2)) ++ E) (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd
          · exact h2
          · exact h1 d hd) hy
      simpa using this

theorem natF_ne {n : Nat} (h : 0 < n) : (natF n : F) ≠ 0 := by
  have := SvelteRender.Motion.natF_pos (F := F) n h; grind

theorem div_self_sub {i j : F} (_ : i < j) : (i - i) / (j - i) = 0 := by grind

/-- **At the time of a keyframe the property has the value of the keyframe** (transition.run.css): at the fraction k / n
    of the duration, for the keyframe `k` of n + 1. -/
theorem keyframeValue_at {p : String} {kfs : List Keyframe} {n k : Nat} {kf : Keyframe} {a : String} (hl : kfs.length = n + 1)
    (hn : 0 < n) (hk : kfs[k]? = some kf) (ha : kf.lookup p = some a) :
    keyframeValue H p kfs (natF k / natF n) = some a := by
  obtain ⟨A, B, he, hA⟩ : ∃ A B, kfs = A ++ kf :: B ∧ A.length = k := by
    have hlt := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨kfs.take k, kfs.drop (k + 1), ?_, by simp; omega⟩
    have := List.getElem?_eq_some_iff.mp hk
    rw [← this.2]; simp
  have hn1 : kfs.length - 1 = n := by omega
  rcases keyframeValue_from H (y := natF k) he hA ha (Std.le_refl _) with h | h
  · rw [hn1] at h
    rw [h]
    have hy : (natF k / natF n * natF n : F) = natF k := by have := natF_ne (F := F) hn; grind
    rw [hy]
    generalize hR : (points p (k + 1) B).map (fun d => (d.1, some d.2)) ++ _ = R
    cases R with
    | nil => rfl
    | cons d R =>
      obtain ⟨j, b⟩ := d
      have hj : k < j ∨ (j = n ∧ ((points p 0 kfs).getLast?.map (·.1)) ≠ some n) := by
        cases hq : points p (k + 1) B with
        | nil =>
          rw [hq] at hR
          simp only [List.map_nil, List.nil_append] at hR
          split at hR
          · cases hR
          · rename_i hh; simp only [List.cons.injEq, Prod.mk.injEq] at hR; exact .inr ⟨hR.1.1.symm, hh⟩
        | cons e R' =>
          rw [hq] at hR
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hR
          have := points_pos p B (k + 1) e (by rw [hq]; simp)
          left; rw [← hR.1.1]; omega
      have hj : k < j := by
        rcases hj with hj | ⟨hj, hq⟩
        · exact hj
        · -- the point `k` is not the last keyframe
          have hkn : k ≤ n := by have := congrArg List.length he; simp at this; omega
          rcases Nat.lt_or_eq_of_le hkn with h | h
          · omega
          · exfalso
            apply hq
            have hB : B = [] := by
              have := congrArg List.length he; simp at this
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [he, hB, points_append, points, ha]
            simp [points, hA, h]
      have := natF_lt (F := F) hj
      rw [between, ite_eq_left this, div_self_sub this, H.mix_zero]
  · rw [hn1] at h; exact absurd h (natF_ne hn)

/-- **Between two neighbouring keyframes the value is interpolated between theirs** (transition.run.css): at the
    position `y` (counted in steps of 1 / n of the duration) between the keyframes `k` and k + 1. -/
theorem keyframeValue_between {p : String} {kfs : List Keyframe} {n k : Nat} {kf kf' : Keyframe} {a b : String} {y : F}
    (hl : kfs.length = n + 1) (hk : kfs[k]? = some kf) (hk' : kfs[k + 1]? = some kf') (ha : kf.lookup p = some a)
    (hb : kf'.lookup p = some b) (h1 : natF k ≤ y) (h2 : y < natF (k + 1)) :
    keyframeValue H p kfs (y / natF n) = H.mix p (some a) (some b) (y - natF k) := by
  have hlt := (List.getElem?_eq_some_iff.mp hk').1
  have hn : 0 < n := by omega
  obtain ⟨A, B, he, hA⟩ : ∃ A B, kfs = A ++ kf :: kf' :: B ∧ A.length = k := by
    refine ⟨kfs.take k, kfs.drop (k + 2), ?_, by simp; omega⟩
    have e1 := List.getElem?_eq_some_iff.mp hk
    have e2 := List.getElem?_eq_some_iff.mp hk'
    rw [← e1.2, ← e2.2]; simp
  have hn1 : kfs.length - 1 = n := by omega
  rcases keyframeValue_from H (y := y) he hA ha h1 with h | h
  · rw [hn1] at h
    have hy : (y / natF n * natF n : F) = y := by have := natF_ne (F := F) hn; grind
    rw [h, hy, points, hb]
    simp only [List.map_cons, List.cons_append]
    rw [between, ite_eq_left h2]
    congr 1
    simp only [natF]; grind
  · rw [hn1] at h; exact absurd h (natF_ne hn)

/-- A property that no keyframe sets is not set. -/
theorem keyframeValue_none {p : String} {kfs : List Keyframe} (h : ∀ kf ∈ kfs, kf.lookup p = none) (q : F) :
    keyframeValue H p kfs q = none := by
  have : ∀ i, points p i kfs = [] := by
    induction kfs with
    | nil => intro i; rfl
    | cons kf kfs ih => intro i; rw [points, h kf (by simp)]; exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _
  unfold keyframeValue; rw [this]

end SvelteRender.Pkg13Transitions06
