/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the three productions that tell white space
  code points apart (`isSpecial`): the comments of a start tag (sec-attributes-syntax,
  `StartTagComment`), which end at a line feed, and the escapes of style sheets
  (sec-style-sheet-syntax-identifiers), which consume the code point after `\`. Under the
  conditions of `Swap` they behave the same on both texts, so that `sim` holds for the whole
  grammar.
-/
import SvelteSyntax.Pkg00Front03Sim

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Behave

section
variable {segs : List Seg} {X₁ X₂ : Ext}

/-- The results of `e` in the two texts of a `Swap` correspond at the position after `pre`
    (sec-match). -/
def SimE (segs : List Seg) (X₁ X₂ : Ext) (e : Expr) (pre post : List Seg) (Γ : Env) : Prop :=
  ∀ r, Match grammar (srcL segs) X₁ e (left pre).length Γ r →
    ∃ r₂, Match grammar (srcR segs) X₂ e (right pre).length Γ r₂ ∧ Rel pre post r r₂

/-- `sim_aux` for an expression without nonterminals (sec-match). -/
theorem simE_of_ready (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {css : Bool} {e : Expr}
    {pre post : List Seg} {Γ : Env} (hr : ready false css e = true)
    (hv : VarAt segs (left pre).length → (behave css e).full = true) (h : segs = pre ++ post)
    (hΓ : EnvOk Γ) (hst : css = true → StyleBefore pre) : SimE segs X₁ X₂ e pre post Γ :=
  fun _ hm => (sim_aux hs hX false (by simp) hm).1 css hr hv pre post h rfl hΓ hst

/-- Ordered choice (sec-match step 8). -/
theorem SimE.choice {a b : Expr} {pre post : List Seg} {Γ : Env}
    (ha : SimE segs X₁ X₂ a pre post Γ) (hb : SimE segs X₁ X₂ b pre post Γ) :
    SimE segs X₁ X₂ (.choice a b) pre post Γ := by
  intro r hm
  cases hm with
  | choiceOk hm =>
    obtain ⟨r₂, h1, h2⟩ := ha _ hm
    obtain ⟨j₂, mid, post', rfl, -⟩ := h2.some
    exact ⟨_, .choiceOk h1, h2⟩
  | choiceNext hm hm2 =>
    obtain ⟨r₂, h1, h2⟩ := ha _ hm
    rw [h2.none] at h1
    obtain ⟨r₃, h3, h4⟩ := hb _ hm2
    exact ⟨_, .choiceNext h1 h3, h4⟩

/-- An optional part (sec-match step 9). -/
theorem SimE.opt {a : Expr} {pre post : List Seg} {Γ : Env} (hΓ : EnvOk Γ)
    (ha : SimE segs X₁ X₂ a pre post Γ) : SimE segs X₁ X₂ (.opt a) pre post Γ := by
  intro r hm
  cases hm with
  | optOk hm =>
    obtain ⟨r₂, h1, h2⟩ := ha _ hm
    obtain ⟨j₂, mid, post', rfl, -⟩ := h2.some
    exact ⟨_, .optOk h1, h2⟩
  | optNone hm =>
    obtain ⟨r₂, h1, h2⟩ := ha _ hm
    rw [h2.none] at h1
    exact ⟨_, .optNone h1, rfl, hΓ, [], post, rfl, by simp, by simp⟩

/-- A sequence that begins with a literal (sec-match steps 1 and 7). -/
theorem SimE.lit {cps : List Nat} (hs : Swap segs) (hc : ∀ c ∈ cps, ¬ WhiteSpace c) {b : Expr}
    {pre post : List Seg} (h : segs = pre ++ post) {Γ : Env}
    (hb : ∀ post', post = cps.map .c ++ post' → SimE segs X₁ X₂ b (pre ++ cps.map .c) post' Γ) :
    SimE segs X₁ X₂ (.seq (.lit cps false) b) pre post Γ := by
  intro r hm
  rcases lit_sim hs false cps hc pre post h with ⟨h1, h2⟩ | ⟨h1, h2, ds, post', hp, _, he⟩
  · have hn : Match grammar (srcL segs) X₁ (.lit cps false) (left pre).length Γ none := by
      simpa [litStep, h1] using Match.lit (g := grammar) (S := srcL segs) (X := X₁) (cps := cps)
        (ci := false) (i := (left pre).length) (Γ := Γ)
    have hn2 : Match grammar (srcR segs) X₂ (.lit cps false) (right pre).length Γ none := by
      simpa [litStep, h2] using Match.lit (g := grammar) (S := srcR segs) (X := X₂) (cps := cps)
        (ci := false) (i := (right pre).length) (Γ := Γ)
    rw [hm.det (.seqFail hn)]
    exact ⟨none, .seqFail hn2, trivial⟩
  · have he := he rfl
    subst he
    have hl : (left (pre ++ ds.map .c)).length = (left pre).length + ds.length := by
      simp [left_append, left_chars]
    have hr : (right (pre ++ ds.map .c)).length = (right pre).length + ds.length := by
      simp [right_append, right_chars]
    have hn : Match grammar (srcL segs) X₁ (.lit ds false) (left pre).length Γ
        (some ((left (pre ++ ds.map .c)).length, Γ)) := by
      simpa [litStep, h1, hl] using Match.lit (g := grammar) (S := srcL segs) (X := X₁) (cps := ds)
        (ci := false) (i := (left pre).length) (Γ := Γ)
    have hn2 : Match grammar (srcR segs) X₂ (.lit ds false) (right pre).length Γ
        (some ((right (pre ++ ds.map .c)).length, Γ)) := by
      simpa [litStep, h2, hr] using Match.lit (g := grammar) (S := srcR segs) (X := X₂) (cps := ds)
        (ci := false) (i := (right pre).length) (Γ := Γ)
    cases hm with
    | seqFail hm => cases hm.det hn
    | seqOk hm hm2 =>
      cases hm.det hn
      obtain ⟨r₂, h3, h4⟩ := hb post' hp _ hm2
      exact ⟨r₂, .seqOk hn2 h3, hp ▸ h4.mono⟩

/-- A sequence that begins with a character class, where no replaced run stands (sec-match
    steps 2 and 7). -/
theorem SimE.cls {neg : Bool} {rs : List (Nat × Nat)} {b : Expr} {pre post : List Seg}
    (h : segs = pre ++ post) {Γ : Env} (hv : post = [] ∨ ∃ n rest, post = .c n :: rest)
    (hb : ∀ n post', post = .c n :: post' → (inRanges n rs != neg) = true →
      SimE segs X₁ X₂ b (pre ++ [.c n]) post' Γ) :
    SimE segs X₁ X₂ (.seq (.cls neg rs) b) pre post Γ := by
  intro r hm
  have h1 := getL0 h
  have h2 := getR0 h
  have m1 := Match.cls (g := grammar) (S := srcL segs) (X := X₁) (neg := neg) (rs := rs)
    (i := (left pre).length) (Γ := Γ)
  have m2 := Match.cls (g := grammar) (S := srcR segs) (X := X₂) (neg := neg) (rs := rs)
    (i := (right pre).length) (Γ := Γ)
  rcases hv with rfl | ⟨n, rest, rfl⟩
  · simp only [left_nil, right_nil, List.getElem?_nil] at h1 h2
    simp only [clsStep, h1, h2, Option.map_none] at m1 m2
    rw [hm.det (.seqFail m1)]
    exact ⟨none, .seqFail m2, trivial⟩
  · simp only [left_cons, right_cons, Seg.l, Seg.r, List.cons_append,
      List.getElem?_cons_zero] at h1 h2
    simp only [clsStep, h1, h2] at m1 m2
    by_cases hq : (inRanges n rs != neg) = true
    · simp only [hq, ite_true, Option.map_some] at m1 m2
      have hl : (left (pre ++ [.c n])).length = (left pre).length + 1 := by
        simp [left_append, left_cons, left_nil, Seg.l]
      have hr : (right (pre ++ [.c n])).length = (right pre).length + 1 := by
        simp [right_append, right_cons, right_nil, Seg.r]
      rw [← hl] at m1
      rw [← hr] at m2
      cases hm with
      | seqFail hm => cases hm.det m1
      | seqOk hm hm2 =>
        cases hm.det m1
        obtain ⟨r₂, h3, h4⟩ := hb n rest rfl hq _ hm2
        exact ⟨r₂, .seqOk m2 h3, Rel.mono (mid := [.c n]) h4⟩
    · simp only [hq, Bool.false_eq_true, ite_false, Option.map_none] at m1 m2
      rw [hm.det (.seqFail m1)]
      exact ⟨none, .seqFail m2, trivial⟩

/-! ## The comments of a start tag -/

/-- The rest of the line `[^\n]*` (sec-attributes-syntax, `StartTagComment`) ends at the same place
    in both texts (`Swap.comment`). -/
theorem line_sim (hs : Swap segs) (Γ : Env) : ∀ (post p m : List Seg),
    segs = p ++ .c 47 :: .c 47 :: m ++ post → 10 ∉ left m →
    ∃ mid post', post = mid ++ post' ∧
      Match grammar (srcL segs) X₁ (.star (.cls true [(10, 10)]))
        (left (p ++ .c 47 :: .c 47 :: m)).length Γ
        (some ((left (p ++ .c 47 :: .c 47 :: m ++ mid)).length, Γ)) ∧
      Match grammar (srcR segs) X₂ (.star (.cls true [(10, 10)]))
        (right (p ++ .c 47 :: .c 47 :: m)).length Γ
        (some ((right (p ++ .c 47 :: .c 47 :: m ++ mid)).length, Γ)) := by
  have clsAt : ∀ {S : Array Nat} {X : Ext} {i c : Nat}, S[i]? = some c →
      Match grammar S X (.cls true [(10, 10)]) i Γ (if c = 10 then none else some (i + 1, Γ)) := by
    intro S X i c hc
    have := Match.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(10, 10)]) (i := i)
      (Γ := Γ)
    by_cases h10 : c = 10
    · subst h10
      simpa [clsStep, hc, inRanges] using this
    · have : (inRanges c [(10, 10)] != true) = true := by
        simp [inRanges]; omega
      have hm := Match.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(10, 10)])
        (i := i) (Γ := Γ)
      simpa [clsStep, hc, this, h10] using hm
  have clsEnd : ∀ {S : Array Nat} {X : Ext} {i : Nat}, S[i]? = none →
      Match grammar S X (.cls true [(10, 10)]) i Γ none := by
    intro S X i hc
    have hm := Match.cls (g := grammar) (S := S) (X := X) (neg := true) (rs := [(10, 10)])
      (i := i) (Γ := Γ)
    simpa [clsStep, hc] using hm
  have stay : ∀ (post p m : List Seg), 
      Match grammar (srcL segs) X₁ (.cls true [(10, 10)]) (left (p ++ .c 47 :: .c 47 :: m)).length Γ
        none →
      Match grammar (srcR segs) X₂ (.cls true [(10, 10)])
        (right (p ++ .c 47 :: .c 47 :: m)).length Γ none →
      ∃ mid post', post = mid ++ post' ∧
      Match grammar (srcL segs) X₁ (.star (.cls true [(10, 10)]))
        (left (p ++ .c 47 :: .c 47 :: m)).length Γ
        (some ((left (p ++ .c 47 :: .c 47 :: m ++ mid)).length, Γ)) ∧
      Match grammar (srcR segs) X₂ (.star (.cls true [(10, 10)]))
        (right (p ++ .c 47 :: .c 47 :: m)).length Γ
        (some ((right (p ++ .c 47 :: .c 47 :: m ++ mid)).length, Γ)) := by
    intro post p m h1 h2
    exact ⟨[], post, rfl, by rw [List.append_nil]; exact .starDone h1,
      by rw [List.append_nil]; exact .starDone h2⟩
  intro post
  induction post with
  | nil =>
    intro p m h _
    refine stay _ p m (clsEnd ?_) (clsEnd ?_)
    · rw [getL0 h]; rfl
    · rw [getR0 h]; rfl
  | cons s post ih =>
    intro p m h hm
    generalize hP : p ++ .c 47 :: .c 47 :: m = P at *
    have more : (10 ∉ s.l) → (∀ k (hk : k < s.l.length),
          (srcL segs)[(left P).length + k]? = some s.l[k]) →
        (∀ k (hk : k < s.r.length), (srcR segs)[(right P).length + k]? = some s.r[k]) →
        10 ∉ s.r →
        ∃ mid post', s :: post = mid ++ post' ∧
          Match grammar (srcL segs) X₁ (.star (.cls true [(10, 10)])) (left P).length Γ
            (some ((left (P ++ mid)).length, Γ)) ∧
          Match grammar (srcR segs) X₂ (.star (.cls true [(10, 10)])) (right P).length Γ
            (some ((right (P ++ mid)).length, Γ)) := by
      intro h1 h2 h3 h4
      have hP' : p ++ .c 47 :: .c 47 :: (m ++ [s]) = P ++ [s] := by rw [← hP]; simp
      obtain ⟨mid, post', hp, m1, m2⟩ := ih p (m ++ [s]) (by rw [hP']; simp [h]) (by
        rw [left_append, left_cons, left_nil]
        simp [hm, h1])
      rw [hP'] at m1 m2
      refine ⟨s :: mid, post', by simp [hp], ?_, ?_⟩
      · refine star_through (n := s.l.length) (fun k hk => ?_) ?_
        · have := clsAt (X := X₁) (h2 k hk)
          have hne : s.l[k] ≠ 10 := fun he => h1 (he ▸ List.getElem_mem _)
          simpa [hne] using this
        · have e : (left (P ++ [s])).length = (left P).length + s.l.length := by
            simp [left_append, left_cons, left_nil]
          rw [← e]; simpa using m1
      · refine star_through (n := s.r.length) (fun k hk => ?_) ?_
        · have := clsAt (X := X₂) (h3 k hk)
          have hne : s.r[k] ≠ 10 := fun he => h4 (he ▸ List.getElem_mem _)
          simpa [hne] using this
        · have e : (right (P ++ [s])).length = (right P).length + s.r.length := by
            simp [right_append, right_cons, right_nil]
          rw [← e]; simpa using m2
    have hh : ∀ {i c : Nat} {S : Array Nat} {X : Ext}, S[i]? = some c → c = 10 →
        Match grammar S X (.cls true [(10, 10)]) i Γ none := by
      intro i c S X hc h10
      simpa [h10] using clsAt (X := X) hc
    cases s with
    | c n =>
      by_cases h10 : n = 10
      · have := stay (.c n :: post) p m (by
            rw [hP]
            exact hh (by rw [getL0 h, left_cons]; rfl) h10) (by
            rw [hP]
            exact hh (by rw [getR0 h, right_cons]; rfl) h10)
        rwa [hP] at this
      · refine more (by simp [Seg.l]; omega) (fun k hk => ?_) (fun k hk => ?_)
          (by simp [Seg.r]; omega)
        · have : k = 0 := by simpa [Seg.l] using hk
          subst this
          rw [Nat.add_zero, getL0 h, left_cons]; rfl
        · have : k = 0 := by simpa [Seg.r] using hk
          subst this
          rw [Nat.add_zero, getR0 h, right_cons]; rfl
    | w a b =>
      rcases hs.comment P a b post p m h hP.symm hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact more h1 (fun k hk => hs.getA h hk) (fun k hk => hs.getB h hk) h2
      · have := stay (.w a b :: post) p m (by
            rw [hP]
            refine hh ?_ rfl
            rw [getL0 h, left_cons]
            cases a with
            | nil => cases h1
            | cons x a => cases h1; rfl) (by
            rw [hP]
            refine hh ?_ rfl
            rw [getR0 h, right_cons]
            cases b with
            | nil => cases h2
            | cons x b => cases h2; rfl)
        rwa [hP] at this

/-- `StartTagComment` (sec-attributes-syntax) in the two texts of a `Swap`. -/
theorem comment_sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {pre post : List Seg}
    (h : segs = pre ++ post) {Γ : Env} (hΓ : EnvOk Γ) :
    SimE segs X₁ X₂ rule57 pre post Γ := by
  have nows : ∀ cps ∈ [[47, 47], [47, 42]], ∀ c ∈ cps, ¬ WhiteSpace c := by
    intro cps h1 c h2
    refine not_ws_of_list ?_
    revert c cps
    decide
  refine SimE.choice (SimE.lit hs (nows _ (by simp)) h ?_) (SimE.lit hs (nows _ (by simp)) h ?_)
  · intro post' hp r hm
    obtain ⟨mid, post'', hp', m1, m2⟩ := line_sim (X₁ := X₁) (X₂ := X₂) hs Γ post' pre []
      (by simp [h, hp]) (by simp [left_nil])
    have e : pre ++ [47, 47].map .c = pre ++ .c 47 :: .c 47 :: [] := rfl
    rw [e] at hm ⊢
    rw [hm.det m1]
    exact ⟨_, m2, rfl, hΓ, mid, post'', hp', rfl, rfl⟩
  · intro post' hp
    exact simE_of_ready hs hX (css := false) (by decide +kernel) (fun _ => by decide +kernel)
      (by simp [h, hp]) hΓ (by simp)

/-! ## The escapes of style sheets -/

/-- After `\` and up to six hexadecimal digits in a style sheet, no replaced run stands
    (`Swap.style`). -/
theorem Swap.after_esc (hs : Swap segs) {pre post : List Seg} (h : segs = pre ++ post)
    (hst : StyleBefore pre) (he : EscBefore pre) : post = [] ∨ ∃ n rest, post = .c n :: rest := by
  match post with
  | [] => exact .inl rfl
  | .c n :: rest => exact .inr ⟨n, rest, rfl⟩
  | .w a b :: rest => exact absurd he (hs.style _ _ _ _ h hst).2.2

/-- The digits of `CssIdentifierEscape` (sec-style-sheet-syntax-identifiers). -/
theorem isHex_of {n : Nat}
    (h : (inRanges n [(48, 57), (65, 70), (97, 102)] != false) = true) : IsHex n := by
  simpa [inRanges, IsHex, and_comm] using h

/-- The text ends with `\` and `k` hexadecimal digits (sec-style-sheet-syntax-identifiers). -/
def EscAt (k : Nat) (pre : List Seg) : Prop :=
  ∃ p hs, (∀ h ∈ hs, IsHex h) ∧ hs.length = k ∧ pre = p ++ (92 :: hs).map .c

/-- An escape ends the text (sec-style-sheet-syntax-identifiers). -/
theorem EscAt.before {k : Nat} {pre : List Seg} (h : EscAt k pre) (hk : k ≤ 6) : EscBefore pre := by
  obtain ⟨p, hs, h1, h2, h3⟩ := h
  exact ⟨p, hs, h1, by omega, .inl h3⟩

/-- One more digit (sec-style-sheet-syntax-identifiers). -/
theorem EscAt.succ {k : Nat} {pre : List Seg} (h : EscAt k pre) {n : Nat} (hn : IsHex n) :
    EscAt (k + 1) (pre ++ [.c n]) := by
  obtain ⟨p, hs, h1, h2, rfl⟩ := h
  refine ⟨p, hs ++ [n], ?_, by simp [h2], by simp⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · rw [List.mem_singleton.mp hx]; exact hn

/-- The white space that an escape consumes (sec-style-sheet-syntax-identifiers). -/
theorem escWs_sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {rs : List (Nat × Nat)} {k : Nat}
    (hk : k ≤ 6) {pre post : List Seg} (h : segs = pre ++ post) {Γ : Env} (hΓ : EnvOk Γ)
    (hst : StyleBefore pre) (he : EscAt k pre) :
    SimE segs X₁ X₂ (.opt (.choice (.lit [13, 10] false) (.cls false rs))) pre post Γ := by
  have hpost := hs.after_esc h hst (he.before hk)
  have hnv : ∀ {pre post : List Seg}, segs = pre ++ post →
      (post = [] ∨ ∃ n rest, post = .c n :: rest) → ¬ VarAt segs (left pre).length := by
    intro pre post h hp hv
    obtain ⟨a, b, rest, rfl⟩ := (hs.varAt_iff h).mp hv
    rcases hp with hp | ⟨n, rest', hp⟩ <;> cases hp
  refine SimE.opt hΓ (SimE.choice ?_ ?_)
  · intro r hm
    have hstay : ∀ {S : Array Nat} {i : Nat} {X : Ext} {b : Bool}, litAt S false [13, 10] i = b →
        Match grammar S X (.lit [13, 10] false) i Γ (if b then some (i + 2, Γ) else none) := by
      intro S i X b hb
      have := Match.lit (g := grammar) (S := S) (X := X) (cps := [13, 10]) (ci := false) (i := i)
        (Γ := Γ)
      cases b <;> simpa [litStep, hb] using this
    -- what stands at the two positions
    have key : (litAt (srcL segs) false [13, 10] (left pre).length = false ∧
        litAt (srcR segs) false [13, 10] (right pre).length = false) ∨
        (∃ rest, post = .c 13 :: .c 10 :: rest) := by
      have e1 := getL0 h
      have e2 := getR0 h
      rcases hpost with rfl | ⟨n, rest, rfl⟩
      · refine .inl ⟨?_, ?_⟩
        · unfold litAt; rw [e1]; rfl
        · unfold litAt; rw [e2]; rfl
      · rw [left_cons] at e1
        rw [right_cons] at e2
        simp only [Seg.l, Seg.r, List.cons_append, List.getElem?_cons_zero] at e1 e2
        by_cases h13 : n = 13
        · subst h13
          have h' : segs = (pre ++ [.c 13]) ++ rest := by simp [h]
          have hesc : EscBefore (pre ++ [.c 13]) := by
            obtain ⟨p, hs', h1, h2, rfl⟩ := he
            exact ⟨p, hs', h1, by omega, .inr (by simp)⟩
          have f1 := getL0 h'
          have f2 := getR0 h'
          have l1 : (left (pre ++ [.c 13])).length = (left pre).length + 1 := by
            simp [left_append, left_cons, left_nil, Seg.l]
          have l2 : (right (pre ++ [.c 13])).length = (right pre).length + 1 := by
            simp [right_append, right_cons, right_nil, Seg.r]
          rw [l1] at f1
          rw [l2] at f2
          rcases hs.after_esc h' (hst.mono _) hesc with rfl | ⟨n, rest, rfl⟩
          · refine .inl ⟨?_, ?_⟩
            · simp [litAt, e1, f1, left_nil]
            · simp [litAt, e2, f2, right_nil]
          · rw [left_cons] at f1
            rw [right_cons] at f2
            simp only [Seg.l, Seg.r, List.cons_append, List.getElem?_cons_zero] at f1 f2
            by_cases h10 : n = 10
            · subst h10; exact .inr ⟨rest, rfl⟩
            · refine .inl ⟨?_, ?_⟩
              · simp [litAt, e1, f1, h10]
              · simp [litAt, e2, f2, h10]
        · refine .inl ⟨?_, ?_⟩
          · simp [litAt, e1, h13]
          · simp [litAt, e2, h13]
    rcases key with ⟨h1, h2⟩ | ⟨rest, rfl⟩
    · rw [hm.det (hstay h1)]
      exact ⟨_, hstay h2, trivial⟩
    · have e1 : ∀ k, (srcL segs)[(left pre).length + k]? = (13 :: 10 :: left rest)[k]? := by
        intro k; rw [getL h]; rfl
      have e2 : ∀ k, (srcR segs)[(right pre).length + k]? = (13 :: 10 :: right rest)[k]? := by
        intro k; rw [getR h]; rfl
      have h1 : litAt (srcL segs) false [13, 10] (left pre).length = true := by
        have a0 := e1 0; have a1 := e1 1
        simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at a0 a1
        simp [litAt, a0, a1]
      have h2 : litAt (srcR segs) false [13, 10] (right pre).length = true := by
        have a0 := e2 0; have a1 := e2 1
        simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at a0 a1
        simp [litAt, a0, a1]
      rw [hm.det (hstay h1)]
      refine ⟨_, hstay h2, rfl, hΓ, [.c 13, .c 10], rest, rfl, ?_, ?_⟩
      · simp [left_append, left_cons, left_nil, Seg.l]
      · simp [right_append, right_cons, right_nil, Seg.r]
  · exact simE_of_ready hs hX (css := false) rfl (fun hv => absurd hv (hnv h hpost)) h hΓ (by simp)

/-- One optional digit of an escape, and what follows (sec-style-sheet-syntax-identifiers). -/
theorem escDigit_sim (hs : Swap segs) {e : Expr} {k : Nat} (hk : k ≤ 6)
    (he : ∀ k' pre post Γ, (k' = k ∨ k' = k + 1) → segs = pre ++ post → EnvOk Γ → StyleBefore pre →
      EscAt k' pre → SimE segs X₁ X₂ e pre post Γ)
    {pre post : List Seg} (h : segs = pre ++ post) {Γ : Env} (hΓ : EnvOk Γ)
    (hst : StyleBefore pre) (hesc : EscAt k pre) :
    SimE segs X₁ X₂ (.seq (.opt (.cls false [(48, 57), (65, 70), (97, 102)])) e) pre post Γ := by
  have hpost := hs.after_esc h hst (hesc.before hk)
  -- the digit followed by `e`, or `e` alone
  have h1 := SimE.cls (X₁ := X₁) (X₂ := X₂) (neg := false) (b := e) h (Γ := Γ) hpost
    (fun n post' hp hq => he (k + 1) _ _ Γ (.inr rfl) (by simp [h, hp]) hΓ (hst.mono _)
      (hesc.succ (isHex_of hq)))
  have h2 := he k pre post Γ (.inl rfl) h hΓ hst hesc
  have h3 := simE_of_ready (X₁ := X₁) (X₂ := X₂) hs (css := false)
    (e := .cls false [(48, 57), (65, 70), (97, 102)]) (pre := pre) (post := post) (Γ := Γ)
  intro r hm
  have conv : ∀ {S : Array Nat} {X : Ext} {i : Nat} {r : Option (Nat × Env)},
      Match grammar S X (.seq (.opt (.cls false [(48, 57), (65, 70), (97, 102)])) e) i Γ r →
      (∃ j, Match grammar S X (.cls false [(48, 57), (65, 70), (97, 102)]) i Γ (some (j, Γ)) ∧
        Match grammar S X e j Γ r) ∨
      (Match grammar S X (.cls false [(48, 57), (65, 70), (97, 102)]) i Γ none ∧
        Match grammar S X e i Γ r) := by
    intro S X i r hm
    cases hm with
    | seqFail hm => cases hm
    | seqOk hm hm2 =>
      cases hm with
      | optOk hm =>
        generalize ho : some (_, _) = o at hm
        cases hm with
        | cls =>
          have := map_pair_some ho.symm
          obtain ⟨h4, rfl⟩ := this
          refine .inl ⟨_, ?_, hm2⟩
          have := Match.cls (g := grammar) (S := S) (X := X) (neg := false)
            (rs := [(48, 57), (65, 70), (97, 102)]) (i := i) (Γ := Γ)
          rwa [h4] at this
      | optNone hm => exact .inr ⟨hm, hm2⟩
  rcases conv hm with ⟨j, m1, m2⟩ | ⟨m1, m2⟩
  · obtain ⟨r₂, h4, h5⟩ := h1 _ (.seqOk m1 m2)
    refine ⟨r₂, ?_, h5⟩
    cases h4 with
    | seqFail h6 =>
      -- the class fails in the second text only if it fails in the first
      exfalso
      have e1 := getL0 h
      have e2 := getR0 h
      rcases hpost with rfl | ⟨n, rest, rfl⟩
      · have := Match.cls (g := grammar) (S := srcL segs) (X := X₁) (neg := false)
          (rs := [(48, 57), (65, 70), (97, 102)]) (i := (left pre).length) (Γ := Γ)
        simp only [clsStep, e1, left_nil, List.getElem?_nil, Option.map_none] at this
        cases m1.det this
      · have t1 := Match.cls (g := grammar) (S := srcL segs) (X := X₁) (neg := false)
          (rs := [(48, 57), (65, 70), (97, 102)]) (i := (left pre).length) (Γ := Γ)
        have t2 := Match.cls (g := grammar) (S := srcR segs) (X := X₂) (neg := false)
          (rs := [(48, 57), (65, 70), (97, 102)]) (i := (right pre).length) (Γ := Γ)
        simp only [left_cons, right_cons, Seg.l, Seg.r, List.cons_append,
          List.getElem?_cons_zero] at e1 e2
        simp only [clsStep, e1, e2] at t1 t2
        split at t1
        · rename_i hq
          rw [ite_eq_left hq] at t2
          cases h6.det t2
        · cases m1.det t1
    | seqOk h6 h7 => exact .seqOk (.optOk h6) h7
  · obtain ⟨r₂, h4, h5⟩ := h2 _ m2
    refine ⟨r₂, .seqOk (.optNone ?_) h4, h5⟩
    have e1 := getL0 h
    have e2 := getR0 h
    have t1 := Match.cls (g := grammar) (S := srcL segs) (X := X₁) (neg := false)
      (rs := [(48, 57), (65, 70), (97, 102)]) (i := (left pre).length) (Γ := Γ)
    have t2 := Match.cls (g := grammar) (S := srcR segs) (X := X₂) (neg := false)
      (rs := [(48, 57), (65, 70), (97, 102)]) (i := (right pre).length) (Γ := Γ)
    rcases hpost with rfl | ⟨n, rest, rfl⟩
    · simpa only [clsStep, e2, right_nil, List.getElem?_nil, Option.map_none] using t2
    · simp only [left_cons, right_cons, Seg.l, Seg.r, List.cons_append,
        List.getElem?_cons_zero] at e1 e2
      simp only [clsStep, e1, e2] at t1 t2
      split at t1
      · cases m1.det t1
      · rename_i hq
        rwa [ite_eq_right hq] at t2

/-- A `\` with the code point after it (sec-style-sheet-syntax-identifiers) in the two texts. -/
theorem escAny_sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {pre post : List Seg}
    (h : segs = pre ++ post) {Γ : Env} (hΓ : EnvOk Γ) (hst : StyleBefore pre) :
    SimE segs X₁ X₂ (.seq (.lit [92] false) .any) pre post Γ := by
  refine SimE.lit hs ?_ h ?_
  · intro c h1
    refine not_ws_of_list ?_
    revert c; decide
  · intro post' hp
    have h' : segs = (pre ++ [92].map .c) ++ post' := by simp [h, hp]
    have := hs.after_esc h' (hst.mono _)
      (EscAt.before (k := 0) ⟨pre, [], by simp, rfl, rfl⟩ (by omega))
    refine simE_of_ready hs hX (css := false) rfl (fun hv => ?_) h' hΓ (by simp)
    obtain ⟨a, b, rest, rfl⟩ := (hs.varAt_iff h').mp hv
    rcases this with h2 | ⟨n, rest', h2⟩ <;> cases h2

/-- `CssIdentifierEscape` (sec-style-sheet-syntax-identifiers) in the two texts of a `Swap`. -/
theorem escape_sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {pre post : List Seg}
    (h : segs = pre ++ post) {Γ : Env} (hΓ : EnvOk Γ) (hst : StyleBefore pre) :
    SimE segs X₁ X₂ rule179 pre post Γ := by
  refine SimE.choice (SimE.lit hs ?_ h ?_) (escAny_sim hs hX h hΓ hst)
  · intro c h1
    refine not_ws_of_list ?_
    revert c; decide
  · intro post' hp
    have h' : segs = (pre ++ [92].map .c) ++ post' := by simp [h, hp]
    have hst' := hst.mono ([92].map .c)
    have he : EscAt 0 (pre ++ [92].map .c) := ⟨pre, [], by simp, rfl, rfl⟩
    refine SimE.cls h' (hs.after_esc h' hst' (he.before (by omega))) ?_
    intro n post'' hp' hq
    have h'' : segs = (pre ++ [92].map .c ++ [.c n]) ++ post'' := by simp [h', hp']
    refine escDigit_sim hs (k := 1) (by omega) ?_ h'' hΓ (hst'.mono _) (he.succ (isHex_of hq))
    intro k2 pre post Γ hk2 h hΓ hst he
    refine escDigit_sim hs (k := k2) (by omega) ?_ h hΓ hst he
    intro k3 pre post Γ hk3 h hΓ hst he
    refine escDigit_sim hs (k := k3) (by omega) ?_ h hΓ hst he
    intro k4 pre post Γ hk4 h hΓ hst he
    refine escDigit_sim hs (k := k4) (by omega) ?_ h hΓ hst he
    intro k5 pre post Γ hk5 h hΓ hst he
    refine escDigit_sim hs (k := k5) (by omega) ?_ h hΓ hst he
    intro k6 pre post Γ hk6 h hΓ hst he
    exact escWs_sim hs hX (k := k6) (by omega) h hΓ hst he

/-- `sim_aux` for the nonterminals of `isSpecial`. -/
theorem special_sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {n : Nat}
    (hn : isSpecial n = true) {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar (srcL segs) X₁ (.ref n) i Γ r) :
    SimAt segs X₂ (isCss n) (.ref n) i Γ r := by
  intro pre post hsp hi hΓ hst
  subst hi
  have wrap : ∀ b, grammar.rules[n]? = some b → SimE segs X₁ X₂ b pre post Γ →
      ∃ r₂, Match grammar (srcR segs) X₂ (.ref n) (right pre).length Γ r₂ ∧ Rel pre post r r₂ := by
    intro b hb hsim
    generalize he : Expr.ref n = e at h
    cases h with
    | @ref n' b' _ _ r' hb' hm =>
      cases he
      rw [hb] at hb'
      cases hb'
      obtain ⟨r₂, h2, h3⟩ := hsim _ hm
      refine ⟨_, .ref hb h2, ?_⟩
      cases r' with
      | none => rw [h3.none]; trivial
      | some p =>
        obtain ⟨j₂, mid, post', rfl, hp, hj, hj2, -⟩ := h3.some
        exact ⟨rfl, hΓ, mid, post', hp, hj, hj2⟩
    | _ => cases he
  simp only [isSpecial, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with (rfl | rfl) | rfl
  · exact wrap rule57 (by decide +kernel) (comment_sim hs hX hsp hΓ)
  · exact wrap rule144 (by decide +kernel) (escAny_sim hs hX hsp hΓ (hst (by decide)))
  · exact wrap rule179 (by decide +kernel) (escape_sim hs hX hsp hΓ (hst (by decide)))

/-- **Match on two texts that differ in white space** (sec-match, notation.ws.in-tags): `sim_aux`
    for every expression that is `ready` with the nonterminals of the grammar. -/
theorem sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env)} (h : Match grammar (srcL segs) X₁ e i Γ r) {css : Bool}
    (hr : ready true css e = true) (hv : VarAt segs i → (behave css e).full = true) :
    SimAt segs X₂ css e i Γ r :=
  (sim_aux hs hX true (fun _ _ hn _ _ _ h => special_sim hs hX hn h) h).1 css hr hv

end

end SvelteSyntax.Pkg00Front03
