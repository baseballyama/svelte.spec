/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: replacing the white space that `_` and `__`
  match (notation.ws.in-tags, notation.ws.optional, notation.ws.line-terminators-in-tags).

  `transfer`: if a source text is matched by the grammar, and runs of white space that its match
  gives to `_` or `__` are replaced by other runs (`Swap`), the new source text is matched by the
  grammar, with the same skeleton.
-/
import SvelteSyntax.Pkg00Front03Special

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Behave

/-- The trees of a forest follow each other in `S[i, j)` (sec-grammar-notation-goal). -/
def Tiled : Nat → Forest → Nat → Prop
  | i, [], j => i ≤ j
  | i, t :: ts, j => i ≤ t.start ∧ t.start ≤ t.stop ∧ Tiled t.stop ts j

/-- A tiled range is a range (sec-grammar-notation-goal). -/
theorem Tiled.le : ∀ {ts : Forest} {i j : Nat}, Tiled i ts j → i ≤ j
  | [], _, _, h => h
  | _ :: _, _, _, h => Nat.le_trans h.1 (Nat.le_trans h.2.1 (Tiled.le h.2.2))

/-- Tiled ranges follow each other (sec-match step 7). -/
theorem Tiled.append : ∀ {ts ts' : Forest} {i j k : Nat}, Tiled i ts j → Tiled j ts' k →
    Tiled i (ts ++ ts') k
  | [], [], _, _, _, h, h' => Nat.le_trans h h'
  | [], _ :: _, _, _, _, h, h' => ⟨Nat.le_trans h h'.1, h'.2⟩
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, h.2.1, Tiled.append h.2.2 h'⟩

/-- **The nodes of a parse tree follow each other** (sec-grammar-notation-goal). -/
theorem tiled_of_match {g : Grammar} (hg : ∀ n, g.hidden n = false) {S : Array Nat} {X : Ext}
    (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → Tiled i ts j := by
  have leaf : ∀ {o : Option Nat} {Γ : Env} {j Γ' ts},
      (o.map (·, Γ, ([] : Forest))) = some (j, Γ', ts) → ts = [] ∧ o = some j := by
    intro o Γ j Γ' ts h
    cases o with
    | none => cases h
    | some k => cases h; exact ⟨rfl, rfl⟩
  induction h with
  | lit => intro j Γ' ts hr; obtain ⟨rfl, h⟩ := leaf hr; exact (litStep_le h).1
  | cls =>
    intro j Γ' ts hr
    obtain ⟨rfl, h⟩ := leaf hr
    have := (clsStep_eq h).1
    exact Nat.le_of_lt (by omega)
  | any =>
    intro j Γ' ts hr
    obtain ⟨rfl, h⟩ := leaf hr
    have := (anyStep_eq h).1
    exact Nat.le_of_lt (by omega)
  | backref => intro j Γ' ts hr; obtain ⟨rfl, h⟩ := leaf hr; exact backrefStep_le h
  | @ext x i Γ =>
    intro j Γ' ts hr
    cases ho : X x i with
    | none => rw [ho] at hr; cases hr
    | some k =>
      rw [ho] at hr; cases hr
      exact ⟨Nat.le_refl _, (hX _ _ _ ho).1, Nat.le_refl _⟩
  | @ref n b i Γ r hb _ ih =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, hg] at hr
      cases hr
      exact ⟨Nat.le_refl _, (ih rfl).le, Nat.le_refl _⟩
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact (ih₁ rfl).append (ih₂ rfl)
  | choiceOk _ ih => exact ih
  | choiceNext _ _ _ ih₂ => exact ih₂
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ hr; cases hr; exact Nat.le_refl _
  | starDone => intro _ _ _ hr; cases hr; exact Nat.le_refl _
  | @starStep _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact (ih₁ rfl).append (ih₂ rfl)
  | plus _ ih => exact ih
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact Nat.le_refl _
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr; exact Nat.le_refl _
    | some p => cases hr

/-- A range of the text is its two parts (sec-grammar-notation-semantics). -/
theorem slice_append (S : Array Nat) {i j k : Nat} (h1 : i ≤ j) (h2 : j ≤ k) :
    slice S i k = slice S i j ++ slice S j k := by
  simp only [slice, ← Array.toList_append]
  rw [Array.extract_append_extract]
  simp [Nat.min_eq_left h1, Nat.max_eq_right h2]

/-- The items of two parts of a match (sec-match step 7). -/
theorem items_append (S : Array Nat) : ∀ {ts ts' : Forest} {i j k : Nat}, Tiled i ts j →
    Tiled j ts' k → items S i k (ts ++ ts') = items S i j ts ++ items S j k ts'
  | [], [], _, _, _, h, h' => by simp [items, slice_append S h h']
  | [], t :: ts', _, _, _, h, h' => by
    simp [items, slice_append S h h'.1]
  | t :: ts, ts', _, _, _, h, h' => by
    simp [items, items_append S h.2.2 h']

/-- **The nodes `_` and `__` are the longest runs of white space** (sec-white-space-syntax), in the
    range of the match. -/
theorem runs_of_match {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {e : Expr}
    {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ s t, (s, t) ∈ runsL ts → i ≤ s ∧ t ≤ j ∧ WsRun S s t := by
  have hT : ∀ {e i Γ r}, MatchT visible S X e i Γ r → ∀ {j Γ' ts}, r = some (j, Γ', ts) →
      i ≤ j := fun h _ _ _ hr => (tiled_of_match visible_hidden hX h hr).le
  induction h with
  | @lit _ _ i _ =>
    intro j Γ' ts hr s t hm
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; cases hm
  | cls | any | backref =>
    intro j Γ' ts hr s t hm
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; cases hm
  | ext =>
    intro j Γ' ts hr s t hm
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; simp [runsL, runsT] at hm
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr s t hmem
    have h0 := MatchT.ref (g := visible) hb hm
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr h0
      cases hr
      simp only [runsL, runsT, List.append_nil, Bool.false_eq_true, ite_false] at hmem
      split at hmem
      · rename_i hn
        rw [List.mem_singleton] at hmem
        cases hmem
        have h1 := (hide_match h0).toMatch
        exact ⟨Nat.le_refl _, Nat.le_refl _, run_of_match hn h1⟩
      · exact ih rfl s t hmem
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr s t hm
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [runsL_append, List.mem_append] at hm
      have l1 := hT h1 rfl
      have l2 := hT h2 rfl
      rcases hm with hm | hm
      · obtain ⟨a, b, c⟩ := ih₁ rfl s t hm; exact ⟨a, by omega, c⟩
      · obtain ⟨a, b, c⟩ := ih₂ rfl s t hm; exact ⟨by omega, b, c⟩
  | choiceOk _ ih => exact ih
  | choiceNext _ _ _ ih₂ => exact ih₂
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ hr s t hm; cases hr; cases hm
  | starDone => intro _ _ _ hr s t hm; cases hr; cases hm
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr s t hm
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [runsL_append, List.mem_append] at hm
      have l1 := hT h1 rfl
      have l2 := hT h2 rfl
      rcases hm with hm | hm
      · obtain ⟨a, b, c⟩ := ih₁ rfl s t hm; exact ⟨a, by omega, c⟩
      · obtain ⟨a, b, c⟩ := ih₂ rfl s t hm; exact ⟨by omega, b, c⟩
  | plus _ ih => exact ih
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr s t hm
    cases r with
    | none => cases hr
    | some p => cases hr; cases hm
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr s t hm
    cases r with
    | none => cases hr; cases hm
    | some p => cases hr

/-- Whether `e` uses no nonterminal and no external nonterminal
    (sec-grammar-notation-expressions). -/
def noNodes : Expr → Bool
  | .ref _ | .ext _ => false
  | .capture _ e | .opt e | .star e | .plus e | .and e | .not e => noNodes e
  | .seq a b | .choice a b => noNodes a && noNodes b
  | _ => true

/-- A match without nonterminals has no nodes (sec-grammar-notation-goal). -/
theorem forest_nil {g : Grammar} {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) (hn : noNodes e = true) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ts = [] := by
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; rfl
  | ext => cases hn
  | ref => cases hn
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih hn rfl
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    simp only [noNodes, Bool.and_eq_true] at hn
    cases r with
    | none => cases hr
    | some p => cases hr; rw [ih₁ hn.1 rfl, ih₂ hn.2 rfl]; rfl
  | choiceOk _ ih => simp only [noNodes, Bool.and_eq_true] at hn; exact ih hn.1
  | choiceNext _ _ _ ih₂ => simp only [noNodes, Bool.and_eq_true] at hn; exact ih₂ hn.2
  | optOk _ ih => exact ih hn
  | optNone => intro _ _ _ hr; cases hr; rfl
  | starDone => intro _ _ _ hr; cases hr; rfl
  | @starStep _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; rw [ih₁ hn rfl, ih₂ hn rfl]; rfl
  | plus _ ih => exact ih (by simp only [noNodes] at hn ⊢; simp [hn])
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; rfl
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr
    cases r with
    | none => cases hr; rfl
    | some p => cases hr

/-- The replaced runs of the range `S[i, j)` of the first text are matched by `_` or `__` in the
    forest `ts` (notation.ws.optional: "where a production uses `_`"). -/
def Covered (segs : List Seg) (i j : Nat) (ts : Forest) : Prop :=
  ∀ pre a b post, segs = pre ++ .w a b :: post → i ≤ (left pre).length → (left pre).length < j →
    ∃ t, ((left pre).length, t) ∈ runsL ts

section
variable {segs : List Seg} {X₁ X₂ : Ext}

/-- A range without nodes `_` and `__` has no replaced run, so it is the same in both texts
    (notation.ws.in-tags). -/
theorem Covered.plain (hs : Swap segs) {pre mid post : List Seg} (h : segs = pre ++ (mid ++ post))
    {i j : Nat} (hi : i = (left pre).length) (hj : j = (left (pre ++ mid)).length) {ts : Forest}
    (hc : Covered segs i j ts) (hts : runsL ts = []) :
    ∃ ds : List Nat, mid = ds.map .c ∧ slice (srcL segs) i j = ds ∧
      slice (srcR segs) (right pre).length (right (pre ++ mid)).length = ds := by
  subst hi hj
  have : ∀ (l pre' : List Seg), segs = pre' ++ (l ++ post) → (left pre).length ≤ (left pre').length →
      (left (pre' ++ l)).length = (left (pre ++ mid)).length → ∃ ds : List Nat, l = ds.map .c := by
    intro l
    induction l with
    | nil => intro _ _ _ _; exact ⟨[], rfl⟩
    | cons s l ih =>
      intro pre' h1 h2 h3
      obtain ⟨ds, rfl⟩ := ih (pre' ++ [s]) (by simp [h1])
        (by simp only [left_append, List.length_append]; omega) (by rw [← h3]; simp)
      cases s with
      | c n => exact ⟨n :: ds, rfl⟩
      | w a b =>
        have ha := List.length_pos_iff.mpr (hs.run pre' a b _ (by simpa using h1)).1
        obtain ⟨t, ht⟩ := hc pre' a b _ (by simpa using h1) h2 (by
          rw [← h3]
          simp only [left_append, left_cons, Seg.l, List.length_append]
          omega)
        rw [hts] at ht
        cases ht
  obtain ⟨ds, rfl⟩ := this mid pre h (Nat.le_refl _) rfl
  obtain ⟨s1, s2⟩ := slice_plain h
  exact ⟨ds, rfl, s1, s2⟩

/-- A failure in the first text is a failure in the second (sec-match). -/
theorem fail_sim (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {css : Bool} {e : Expr}
    {pre post : List Seg} {i : Nat} {Γ : Env} (h : segs = pre ++ post) (hi : i = (left pre).length)
    (hΓ : EnvOk Γ) (hst : css = true → StyleBefore pre) (hr : ready true css e = true)
    (hb : VarAt segs i → behave css e ≠ bad)
    (hm : MatchT visible (srcL segs) X₁ e i Γ none) :
    MatchT visible (srcR segs) X₂ e (right pre).length Γ none := by
  have hm1 : Match grammar (srcL segs) X₁ e i Γ none := (hide_match hm).toMatch
  obtain ⟨r₂, h2, h3⟩ := sim hs hX hm1 hr (fun hva => Behave.full_of_ne (fun h1 => by
    obtain ⟨c, hc, hw⟩ := hs.varIn h hi hst hva
    have h5 := local_ws hm1 hc hw (X' := X₁) (Γ' := Γ) hc hw
    rw [h1] at h5
    cases h5.1) (hb hva)) pre post h hi hΓ hst
  rw [h3.none] at h2
  obtain ⟨r, h4, h5⟩ := (match_visible h2).toMatchT
  cases r with
  | none => exact h4
  | some p => simp [strip] at h5

/-- After the literal `<style`, `<style` has occurred (sec-style-element). -/
theorem styleBefore_after (hs : Swap segs) {pre mid post : List Seg} (h : segs = pre ++ (mid ++ post))
    {Γ Γ₁ : Env} {i j : Nat} (hi : i = (left pre).length) (hj : j = (left (pre ++ mid)).length)
    (hm : Match grammar (srcL segs) X₁ (.lit styleOpen false) i Γ (some (j, Γ₁))) :
    StyleBefore (pre ++ mid) := by
  subst hi
  generalize ho : some (j, Γ₁) = o at hm
  cases hm with
  | lit =>
    have h4 := (map_pair_some ho.symm).1
    rcases lit_sim hs false styleOpen (by
      intro c hc
      exact not_ws_of_list ((by decide : ∀ c ∈ styleOpen, (wsList false).contains c = false)
        c hc)) pre (mid ++ post) h with ⟨h5, -⟩ | ⟨-, -, ds, post'', hp', hl, he⟩
    · simp [litStep, h5] at h4
    · have he := he rfl
      subst he
      have hj' : j = (left (pre ++ styleOpen.map .c)).length := by
        unfold litStep at h4
        split at h4
        · cases h4; simp [left_append, left_chars]
        · cases h4
      have := (hs.split_unique (pre := pre ++ mid) (post := post)
        (pre' := pre ++ styleOpen.map .c) (post' := post'') (by rw [h]; simp)
        (by rw [h, hp']; simp) (by rw [← hj, ← hj'])).1
      exact ⟨pre, [], by simp [this]⟩

/-- The match in the second text that corresponds to a match in the first one
    (notation.ws.in-tags): `mid` are the pieces matched. -/
def Transferred (segs : List Seg) (X₂ : Ext) (e : Expr) (pre post : List Seg) (i j : Nat)
    (Γ Γ' : Env) (ts : Forest) : Prop :=
  ∃ mid post' ts₂, post = mid ++ post' ∧ j = (left (pre ++ mid)).length ∧ EnvOk Γ' ∧
    MatchT visible (srcR segs) X₂ e (right pre).length Γ
      (some ((right (pre ++ mid)).length, Γ', ts₂)) ∧
    items (srcL segs) i j ts =
      items (srcR segs) (right pre).length (right (pre ++ mid)).length ts₂ ∧
    Tiled (right pre).length ts₂ (right (pre ++ mid)).length

/-- The empty range has no items (sec-grammar-notation-goal). -/
theorem items_empty (S : Array Nat) (i : Nat) : items S i i [] = [] := by
  simp [items, slice, List.extract_eq_take_drop]

/-- The pieces matched make the position grow (sec-match). -/
theorem right_le (pre mid : List Seg) : (right pre).length ≤ (right (pre ++ mid)).length := by
  simp only [right_append, List.length_append]; omega

/-- A match without nodes (sec-match): the matched text is the same in both texts. -/
theorem leaf_transfer (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {css : Bool} {e : Expr}
    (hn : noNodes e = true) {pre post : List Seg} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : segs = pre ++ post) (hi : i = (left pre).length) (hΓ : EnvOk Γ)
    (hst : css = true → StyleBefore pre) (hr : ready true css e = true)
    (hb : VarAt segs i → (behave css e).full = true) (hc : Covered segs i j ts)
    (hm : MatchT visible (srcL segs) X₁ e i Γ (some (j, Γ', ts))) :
    Transferred segs X₂ e pre post i j Γ Γ' ts := by
  have hts := forest_nil hm hn rfl
  subst hts
  obtain ⟨r₂, h2, h3⟩ := sim hs hX (hide_match hm).toMatch hr hb pre post h hi hΓ hst
  simp only [strip, Option.map_some] at h3
  obtain ⟨j₂, mid, post', rfl, hp, hj, rfl, hΓ'⟩ := h3.some
  obtain ⟨r, h4, h5⟩ := (match_visible h2).toMatchT
  cases r with
  | none => simp [strip] at h5
  | some p =>
    obtain ⟨k, Δ, ts₂⟩ := p
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    have := forest_nil h4 hn rfl
    subst this
    obtain ⟨ds, -, s1, s2⟩ := hc.plain hs (by rw [h, hp]) hi hj rfl
    refine ⟨mid, post', [], hp, hj, hΓ', h4, ?_, right_le _ _⟩
    simp only [items, s1, s2]

/-- A lookahead has no nodes (sec-grammar-notation-goal). -/
theorem look_nil {g : Grammar} {S : Array Nat} {X : Ext} {e e' : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) (he : e = .and e' ∨ e = .not e') :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → j = i ∧ Γ' = Γ ∧ ts = [] := by
  intro j Γ' ts hr
  cases h with
  | @and _ _ _ r _ =>
    cases r with
    | none => cases hr
    | some p => cases hr; exact ⟨rfl, rfl, rfl⟩
  | @not _ _ _ r _ =>
    cases r with
    | none => cases hr; exact ⟨rfl, rfl, rfl⟩
    | some p => cases hr
  | _ => rcases he with he | he <;> cases he

/-- A successful lookahead (sec-match steps 12 and 13) in both texts. -/
theorem look_transfer (hs : Swap segs) (hX : ExtRel segs X₁ X₂) {css : Bool} {e e' : Expr}
    (he : e = .and e' ∨ e = .not e') {pre post : List Seg} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : segs = pre ++ post) (hi : i = (left pre).length) (hΓ : EnvOk Γ)
    (hst : css = true → StyleBefore pre) (hr : ready true css e = true)
    (hb : VarAt segs i → behave css e ≠ bad)
    (hm : MatchT visible (srcL segs) X₁ e i Γ (some (j, Γ', ts))) :
    Transferred segs X₂ e pre post i j Γ Γ' ts := by
  obtain ⟨rfl, rfl, rfl⟩ := look_nil hm he rfl
  have hone : behave css e ≠ one := by
    rcases he with rfl | rfl <;> simp only [behave] <;> cases behave css e' <;> simp
  obtain ⟨r₂, h2, h3⟩ := sim hs hX (hide_match hm).toMatch hr
    (fun hva => Behave.full_of_ne hone (hb hva)) pre post h hi hΓ hst
  simp only [strip, Option.map_some] at h3
  obtain ⟨j₂, mid, post', rfl, hp, hj, rfl, -⟩ := h3.some
  obtain ⟨r, h4, h5⟩ := (match_visible h2).toMatchT
  cases r with
  | none => simp [strip] at h5
  | some p =>
    obtain ⟨k, Δ, ts₂⟩ := p
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    obtain ⟨h6, -, rfl⟩ := look_nil h4 he rfl
    refine ⟨mid, post', [], hp, hj, hΓ, h4, ?_, right_le _ _⟩
    rw [h6, items_empty, items_empty]

/-- The node of a nonterminal (sec-grammar-notation-goal). -/
theorem visible_ref {S : Array Nat} {X : Ext} {n i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT visible S X (.ref n) i Γ (some (j, Γ', ts))) :
    ∃ b Δ cs, grammar.rules[n]? = some b ∧ ts = [.node n i j cs] ∧ Γ' = Γ ∧
      MatchT visible S X b i Γ (some (j, Δ, cs)) := by
  generalize he : Expr.ref n = e at h
  generalize ho : some (j, Γ', ts) = o at h
  cases h with
  | @ref n' b _ _ r hb hm =>
    cases he
    cases r with
    | none => cases ho
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at ho
      cases ho
      exact ⟨b, p.2.1, p.2.2, hb, rfl, rfl, hm⟩
  | _ => cases he

/-- The items of one node (sec-grammar-notation-goal). -/
theorem items_node (S : Array Nat) (n i j : Nat) (cs : Forest) :
    items S i j [.node n i j cs] = [itemT S (.node n i j cs)] := by
  simp [items, PNode.start, PNode.stop, slice, List.extract_eq_take_drop]

/-- The replaced runs of the first part of a sequence (sec-match step 7). -/
theorem Covered.left_part (hX₁ : ExtSound External.mayBeEmpty (srcL segs) X₁) {b : Expr}
    {i j k : Nat} {Γ Γ' : Env} {ts ts' : Forest} (hc : Covered segs i k (ts ++ ts'))
    (h : MatchT visible (srcL segs) X₁ b j Γ (some (k, Γ', ts'))) : Covered segs i j ts := by
  intro pre a b post hs h1 h2
  have := (tiled_of_match visible_hidden hX₁ h rfl).le
  obtain ⟨t, ht⟩ := hc pre a b post hs h1 (by omega)
  rw [runsL_append, List.mem_append] at ht
  rcases ht with ht | ht
  · exact ⟨t, ht⟩
  · have := (runs_of_match hX₁ h rfl _ _ ht).1
    omega

/-- The replaced runs of the second part of a sequence (sec-match step 7). -/
theorem Covered.right_part (hs : Swap segs) (hX₁ : ExtSound External.mayBeEmpty (srcL segs) X₁)
    {a : Expr} {i j k : Nat} {Γ Γ' : Env} {ts ts' : Forest} (hc : Covered segs i k (ts ++ ts'))
    (h : MatchT visible (srcL segs) X₁ a i Γ (some (j, Γ', ts))) : Covered segs j k ts' := by
  intro pre a b post h0 h1 h2
  have := (tiled_of_match visible_hidden hX₁ h rfl).le
  obtain ⟨t, ht⟩ := hc pre a b post h0 (by omega) h2
  rw [runsL_append, List.mem_append] at ht
  rcases ht with ht | ht
  · obtain ⟨h3, h4, h5⟩ := runs_of_match hX₁ h rfl _ _ ht
    have h6 := h5.1
    have h7 : t = (left pre).length := by omega
    exact absurd (hs.varAt_ws ⟨pre, a, b, post, h0, rfl⟩) (h7 ▸ h5.2.2)
  · exact ⟨t, ht⟩

/-- Two transferred parts are a transferred sequence (sec-match step 7). -/
theorem Transferred.seq (hX₁ : ExtSound External.mayBeEmpty (srcL segs) X₁) {a b c : Expr}
    {pre post : List Seg} {i j k : Nat} {Γ Γ₁ Γ' : Env} {ts ts' : Forest}
    (ha : MatchT visible (srcL segs) X₁ a i Γ (some (j, Γ₁, ts)))
    (hb : MatchT visible (srcL segs) X₁ b j Γ₁ (some (k, Γ', ts')))
    (hc : ∀ {S X i j k Γ Γ₁ Γ' ts ts'}, MatchT visible S X a i Γ (some (j, Γ₁, ts)) →
      MatchT visible S X b j Γ₁ (some (k, Γ', ts')) →
      MatchT visible S X c i Γ (some (k, Γ', ts ++ ts')))
    (h1 : Transferred segs X₂ a pre post i j Γ Γ₁ ts)
    (h2 : ∀ mid post', post = mid ++ post' → j = (left (pre ++ mid)).length → EnvOk Γ₁ →
      Transferred segs X₂ b (pre ++ mid) post' j k Γ₁ Γ' ts') :
    Transferred segs X₂ c pre post i k Γ Γ' (ts ++ ts') := by
  obtain ⟨mid, post', us, hp, hj, hΓ, m1, i1, t1⟩ := h1
  obtain ⟨mid', post'', us', hp', hj', hΓ', m2, i2, t2⟩ := h2 mid post' hp hj hΓ
  refine ⟨mid ++ mid', post'', us ++ us', by simp [hp, hp'], by simpa using hj', hΓ', ?_, ?_, ?_⟩
  · have := hc m1 m2; simpa using this
  · rw [items_append _ (tiled_of_match visible_hidden hX₁ ha rfl)
      (tiled_of_match visible_hidden hX₁ hb rfl), i1, i2]
    have := items_append (srcR segs) t1 t2
    simpa using this.symm
  · have := t1.append t2; simpa using this

/-- **Replacing the white space that `_` and `__` match** (notation.ws.in-tags): `transfer` for
    every expression of the grammar and every range. -/
theorem transfer_aux (hs : Swap segs) (hX : ExtRel segs X₁ X₂)
    (hX₁ : ExtSound External.mayBeEmpty (srcL segs) X₁) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible (srcL segs) X₁ e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ css pre post, segs = pre ++ post →
      i = (left pre).length → EnvOk Γ → (css = true → StyleBefore pre) →
      ready true css e = true → (VarAt segs i → behave css e ≠ bad) → Covered segs i j ts →
      Transferred segs X₂ e pre post i j Γ Γ' ts := by
  -- a character class is not at a replaced run
  have single : ∀ {i : Nat}, Covered segs i (i + 1) [] → ¬ VarAt segs i := by
    rintro i hc ⟨pre, a, b, post, h, rfl⟩
    obtain ⟨t, ht⟩ := hc pre a b post h (Nat.le_refl _) (by omega)
    cases ht
  induction h with
  | @lit cps ci i Γ =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hb hc
    have hm := MatchT.lit (g := visible) (S := srcL segs) (X := X₁) (cps := cps) (ci := ci) (i := i)
      (Γ := Γ)
    rw [hr] at hm
    refine leaf_transfer hs hX rfl h hi hΓ hst hrd (fun hva => ?_) hc hm
    have := hb hva
    cases cps with
    | nil => rfl
    | cons x cs =>
      simp only [behave] at this ⊢
      split
      · rename_i h1; rw [ite_eq_left h1] at this; exact absurd rfl this
      · rfl
  | @cls neg rs i Γ =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hb hc
    have hm := MatchT.cls (g := visible) (S := srcL segs) (X := X₁) (neg := neg) (rs := rs) (i := i)
      (Γ := Γ)
    rw [hr] at hm
    refine leaf_transfer hs hX rfl h hi hΓ hst hrd (fun hva => ?_) hc hm
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, h1, h2⟩ := hr
    cases h2
    exact absurd hva (single ((clsStep_eq h1).1 ▸ hc))
  | @any i Γ =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hb hc
    have hm := MatchT.any (g := visible) (S := srcL segs) (X := X₁) (i := i) (Γ := Γ)
    rw [hr] at hm
    refine leaf_transfer hs hX rfl h hi hΓ hst hrd (fun hva => ?_) hc hm
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, h1, h2⟩ := hr
    cases h2
    exact absurd hva (single ((anyStep_eq h1).1 ▸ hc))
  | @backref x i Γ =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hb hc
    have hm := MatchT.backref (g := visible) (S := srcL segs) (X := X₁) (x := x) (i := i) (Γ := Γ)
    rw [hr] at hm
    exact leaf_transfer hs hX rfl h hi hΓ hst hrd (fun _ => rfl) hc hm
  | @ext x i Γ =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hb hc
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, h1, h2⟩ := hr
    cases h2
    subst hi
    rcases hX x pre post h with ⟨h3, -⟩ | ⟨mid, post', hp, h3, h4⟩
    · rw [h3] at h1; cases h1
    · rw [h3] at h1
      cases h1
      obtain ⟨ds, -, s1, s2⟩ := hc.plain hs (by rw [h, hp]) rfl rfl rfl
      refine ⟨mid, post', [.ext x (right pre).length (right (pre ++ mid)).length], hp, rfl, hΓ, ?_,
        ?_, Nat.le_refl _, right_le _ _, Nat.le_refl _⟩
      · have := MatchT.ext (g := visible) (S := srcR segs) (X := X₂) (x := x)
          (i := (right pre).length) (Γ := Γ)
        rwa [h4] at this
      · simp only [items, itemT, PNode.start, PNode.stop, s1, s2]
        simp [slice, List.extract_eq_take_drop]
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    have h0 := MatchT.ref (g := visible) hb hm
    rw [hr] at h0
    obtain ⟨b', Δ, cs, hb', rfl, rfl, hm'⟩ := visible_ref h0
    have hbb : some b = some b' := by rw [← hb, ← hb']; rfl
    cases hbb
    have hcc : isCss n = true → css = true := by
      simp only [ready, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true'] at hrd
      exact fun h1 => hrd.resolve_right (by simp [h1])
    by_cases h2 : n < 2
    · obtain ⟨r₂, h3, h4⟩ := sim hs hX (hide_match h0).toMatch hrd (fun hva => by
        refine Behave.full_of_ne ?_ (hbad hva)
        have : ∀ css, behave css (.ref 0) ≠ one ∧ behave css (.ref 1) ≠ one := by decide +kernel
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · exact (this css).1
        · exact (this css).2) pre post h hi hΓ hst
      simp only [strip, Option.map_some] at h4
      obtain ⟨j₂, mid, post', rfl, hp, hj, rfl, -⟩ := h4.some
      obtain ⟨r', h5, h6⟩ := (match_visible h3).toMatchT
      cases r' with
      | none => simp [strip] at h6
      | some p =>
        obtain ⟨k, Δ', ts₂⟩ := p
        simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        obtain ⟨_, _, cs₂, _, rfl, _, _⟩ := visible_ref h5
        refine ⟨mid, post', _, hp, hj, hΓ, h5, ?_, Nat.le_refl _, right_le _ _, Nat.le_refl _⟩
        have hn : n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace := by
          rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
        rw [items_node, items_node]
        simp only [itemT, hn, ite_true]
    · have hn : ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) := by
        rintro (rfl | rfl) <;> exact h2 (by decide)
      have hc' : Covered segs i j cs := by
        intro pre a b post h1 h3 h4
        obtain ⟨t, ht⟩ := hc pre a b post h1 h3 h4
        simp only [runsL, runsT, hn, ite_false, List.append_nil] at ht
        exact ⟨t, ht⟩
      by_cases hsp : isSpecial n = true
      · have hnn : noNodes b = true := by
          simp only [isSpecial, Bool.or_eq_true, beq_iff_eq] at hsp
          rcases hsp with (rfl | rfl) | rfl
          · have : grammar.rules[NT.StartTagComment]? = some rule57 := by decide +kernel
            rw [this] at hb'; cases hb'; decide
          · have : grammar.rules[NT.CssValueEscape]? = some rule144 := by decide +kernel
            rw [this] at hb'; cases hb'; decide
          · have : grammar.rules[NT.CssIdentifierEscape]? = some rule179 := by decide +kernel
            rw [this] at hb'; cases hb'; decide
        obtain ⟨r₂, h3, h4⟩ := sim hs hX (hide_match h0).toMatch hrd (fun hva => by
          refine Behave.full_of_ne ?_ (hbad hva)
          simp only [behave]
          split
          · simp
          · simp only [isSpecial, Bool.or_eq_true, beq_iff_eq] at hsp
            rcases hsp with (rfl | rfl) | rfl <;> decide +kernel) pre post h hi hΓ hst
        simp only [strip, Option.map_some] at h4
        obtain ⟨j₂, mid, post', rfl, hp, hj, rfl, -⟩ := h4.some
        obtain ⟨r', h5, h6⟩ := (match_visible h3).toMatchT
        cases r' with
        | none => simp [strip] at h6
        | some p =>
          obtain ⟨k, Δ', ts₂⟩ := p
          simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          obtain ⟨b₂, _, cs₂, hb₂, rfl, _, h7⟩ := visible_ref h5
          rw [hb'] at hb₂
          cases hb₂
          have e1 := forest_nil hm' hnn rfl
          have e2 := forest_nil h7 hnn rfl
          subst e1 e2
          obtain ⟨ds, -, s1, s2⟩ := hc'.plain hs (by rw [h, hp]) hi hj rfl
          refine ⟨mid, post', _, hp, hj, hΓ, h5, ?_, Nat.le_refl _, right_le _ _, Nat.le_refl _⟩
          rw [items_node, items_node]
          simp only [itemT, hn, ite_false, items, s1, s2]
      · rw [Bool.not_eq_true] at hsp
        have hrr : r = some (j, Δ, cs) := hm.det hm'
        obtain ⟨mid, post', ts₂, hp, hj, -, m, it, tl⟩ := ih hrr (isCss n) pre post h hi hΓ
          (fun h1 => hst (hcc h1)) (ready_rule hb h2 hsp) (fun hva => by
            have := hbad hva
            simp only [behave] at this
            split at this
            · exact absurd rfl this
            · rwa [behave_rule hb h2]) hc'
        refine ⟨mid, post', [.node n (right pre).length (right (pre ++ mid)).length ts₂], hp, hj, hΓ,
          ?_, ?_, Nat.le_refl _, right_le _ _, Nat.le_refl _⟩
        · have := MatchT.ref (g := visible) hb m
          simpa [Grammar.node, visible_hidden] using this
        · rw [items_node, items_node]
          simp only [itemT, hn, ite_false, it]
  | @capture x e i Γ r hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    have h0 := MatchT.capture (x := x) hm
    rw [hr] at h0
    cases r with
    | none => cases hr
    | some p =>
      obtain ⟨j', Γ₁, ts'⟩ := p
      cases hr
      have hrd' := hrd
      simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at hrd'
      obtain ⟨-, rfl⟩ := hrd'
      obtain ⟨mid, post', ts₂, hp, hj, hΓ₁, m, it, tl⟩ := ih rfl css pre post h hi hΓ hst
        (by cases css <;> decide) (fun _ => by cases css <;> decide +kernel) hc
      obtain ⟨r₂, h2, h3⟩ := sim hs hX (hide_match h0).toMatch hrd (fun hva => by
        refine Behave.full_of_ne ?_ (hbad hva)
        rw [behave]
        split <;> simp) pre post h hi hΓ hst
      have m' := MatchT.capture (x := x) m
      have hd := h2.det (hide_match m').toMatch
      subst hd
      simp only [strip, Option.map_some] at h3
      obtain ⟨he, hΓ', -⟩ := h3
      refine ⟨mid, post', ts₂, hp, hj, hΓ', ?_, it, tl⟩
      have := m'
      simp only [Option.map_some] at this
      rw [← he] at this
      exact this
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk a b i Γ j Γ₁ ts r hm hm2 ih ih2 =>
    intro k Γ' ts' hr css pre post h hi hΓ hst hrd hbad hc
    cases r with
    | none => cases hr
    | some p =>
      obtain ⟨k', Δ, us⟩ := p
      cases hr
      have hc1 := hc.left_part hX₁ hm2
      have hc2 := hc.right_part hs hX₁ hm
      have hm1 := (hide_match hm).toMatch
      simp only [strip, Option.map_some] at hm1
      have mk : ∀ {S X i j k Γ Γ₁ Γ' ts ts'}, MatchT visible S X a i Γ (some (j, Γ₁, ts)) →
          MatchT visible S X b j Γ₁ (some (k, Γ', ts')) →
          MatchT visible S X (.seq a b) i Γ (some (k, Γ', ts ++ ts')) := fun h1 h2 => .seqOk h1 h2
      simp only [ready] at hrd
      split at hrd
      · rename_i ha
        subst ha
        simp only [Bool.and_eq_true] at hrd
        refine Transferred.seq hX₁ hm hm2 mk (ih rfl css pre post h hi hΓ hst
          (by simp only [ready]; decide) (fun _ => by simp only [styleOpen, behave]; decide) hc1) ?_
        intro mid post' hp hj hΓ₁
        refine ih2 rfl true (pre ++ mid) post' (by rw [h, hp]; simp) hj hΓ₁ (fun _ => ?_) hrd.1
          (fun _ => ?_) hc2
        · exact styleBefore_after hs (by rw [h, hp]) hi hj hm1
        · intro h1; rw [h1] at hrd; cases hrd.2
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hrd
        obtain ⟨⟨hra, hrb⟩, hend⟩ := hrd
        have hends := ends_match (V := VarAt segs) (fun _ h => hs.varAt_ws h) hm1 rfl
        have notBad : (behave css b).full = true → behave css b ≠ bad := by
          intro h1 h2; rw [h2] at h1; cases h1
        refine Transferred.seq hX₁ hm hm2 mk (ih rfl css pre post h hi hΓ hst hra
          (fun hva h1 => hbad hva (by simp [behave, h1])) hc1) ?_
        intro mid post' hp hj hΓ₁
        refine ih2 rfl css (pre ++ mid) post' (by rw [h, hp]; simp) hj hΓ₁
          (fun hc => (hst hc).mono mid) hrb (fun hvj => ?_) hc2
        by_cases hva : VarAt segs i
        · obtain ⟨c, hcc, hw⟩ := hs.varIn h hi hst hva
          have h5 := local_ws hm1 hcc hw (X' := X₁) (Γ' := Γ) hcc hw
          have h4 := hbad hva
          simp only [behave] at h4
          cases hB : behave css a with
          | fail => rw [hB] at h5; cases h5.1
          | one =>
            rw [hB] at h4
            dsimp only at h4
            split at h4
            · rename_i h1; subst h1; simp [behave, hB]
            · exact absurd rfl h4
          | eps => rw [hB] at h4; exact h4
          | suc =>
            rw [hB] at h5
            obtain ⟨⟨j', h6, h7⟩, -⟩ := h5
            cases h6
            exact absurd (hs.varAt_ws hvj) h7.2.2
          | rel =>
            rw [hB] at h4
            dsimp only at h4
            split at h4
            · rename_i h6
              rw [Bool.or_eq_true] at h6
              rcases h6 with h6 | h6
              · exact absurd hvj (hends.1 h6)
              · exact notBad h6
            · exact absurd rfl h4
          | bad => rw [hB] at h4; exact absurd rfl h4
        · rcases hend with h6 | h6
          · exact absurd hvj (hends.2 h6 hva)
          · exact notBad h6
  | @choiceOk a b i Γ p hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    simp only [ready, Bool.and_eq_true] at hrd
    obtain ⟨mid, post', ts₂, hp, hj, hΓ', m, it, tl⟩ := ih hr css pre post h hi hΓ hst hrd.1
      (fun hva h1 => hbad hva (by simp [behave, h1])) hc
    exact ⟨mid, post', ts₂, hp, hj, hΓ', .choiceOk m, it, tl⟩
  | @choiceNext a b i Γ r hm hm2 ih ih2 =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    simp only [ready, Bool.and_eq_true] at hrd
    have hm1 := (hide_match hm).toMatch
    have hf := fail_sim hs hX h hi hΓ hst hrd.1
      (fun hva h1 => hbad hva (by simp [behave, h1])) hm
    obtain ⟨mid, post', ts₂, hp, hj, hΓ', m, it, tl⟩ := ih2 hr css pre post h hi hΓ hst hrd.2
      (fun hva => by
        have h4 := hbad hva
        obtain ⟨c, hcc, hw⟩ := hs.varIn h hi hst hva
        have h5 := local_ws hm1 hcc hw (X' := X₁) (Γ' := Γ) hcc hw
        simp only [behave] at h4
        cases hB : behave css a with
        | fail => rw [hB] at h4; exact h4
        | one => rw [hB] at h5; cases h5.1
        | eps => rw [hB] at h5; cases h5.1
        | suc => rw [hB] at h5; obtain ⟨⟨_, h6, _⟩, _⟩ := h5; cases h6
        | rel =>
          rw [hB] at h4
          dsimp only at h4
          intro h1
          rw [h1] at h4
          exact h4 (by decide)
        | bad => rw [hB] at h4; exact absurd rfl h4) hc
    exact ⟨mid, post', ts₂, hp, hj, hΓ', .choiceNext hf m, it, tl⟩
  | @optOk e i Γ p hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    obtain ⟨mid, post', ts₂, hp, hj, hΓ', m, it, tl⟩ := ih hr css pre post h hi hΓ hst hrd
      (fun hva h1 => hbad hva (by simp [behave, h1])) hc
    exact ⟨mid, post', ts₂, hp, hj, hΓ', .optOk m, it, tl⟩
  | @optNone e i Γ hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    cases hr
    have hf := fail_sim (e := e) hs hX h hi hΓ hst hrd
      (fun hva h1 => hbad hva (by simp [behave, h1])) hm
    refine ⟨[], post, [], rfl, by simpa using hi, hΓ, by simpa using MatchT.optNone hf, ?_, ?_⟩
    · rw [List.append_nil, items_empty, items_empty]
    · exact right_le _ _
  | @starDone e i Γ hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    cases hr
    simp only [ready, Bool.and_eq_true, bne_iff_ne] at hrd
    have hf := fail_sim hs hX h hi hΓ hst hrd.1.1 (fun _ => hrd.1.2) hm
    refine ⟨[], post, [], rfl, by simpa using hi, hΓ, by simpa using MatchT.starDone hf, ?_, ?_⟩
    · rw [List.append_nil, items_empty, items_empty]
    · exact right_le _ _
  | @starStep e i Γ j Γ₁ ts r hm hm2 ih ih2 =>
    intro k Γ' ts' hr css pre post h hi hΓ hst hrd hbad hc
    cases r with
    | none => cases hr
    | some p =>
      obtain ⟨k', Δ, us⟩ := p
      cases hr
      have hrd' := hrd
      simp only [ready, Bool.and_eq_true, bne_iff_ne] at hrd'
      refine Transferred.seq hX₁ hm hm2 (fun h1 h2 => .starStep h1 h2)
        (ih rfl css pre post h hi hΓ hst hrd'.1.1 (fun _ => hrd'.1.2) (hc.left_part hX₁ hm2)) ?_
      intro mid post' hp hj hΓ₁
      refine ih2 rfl css (pre ++ mid) post' (by rw [h, hp]; simp) hj hΓ₁
        (fun hc => (hst hc).mono mid) hrd (fun _ h1 => ?_) (hc.right_part hs hX₁ hm)
      have := full_star hrd'.1.2 hrd'.2
      rw [h1] at this
      cases this
  | @plus e i Γ r hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    have hrd' := hrd
    simp only [ready, Bool.and_eq_true, bne_iff_ne] at hrd'
    obtain ⟨mid, post', ts₂, hp, hj, hΓ', m, it, tl⟩ := ih hr css pre post h hi hΓ hst
      (ready_plus hrd) (fun _ h1 => by
        have := behave_plus hrd'.1.1.2 hrd'.1.2
        rw [h1] at this
        cases this) hc
    exact ⟨mid, post', ts₂, hp, hj, hΓ', .plus m, it, tl⟩
  | @and e i Γ r hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    have := MatchT.and hm
    rw [hr] at this
    exact look_transfer hs hX (.inl rfl) h hi hΓ hst hrd hbad this
  | @not e i Γ r hm ih =>
    intro j Γ' ts hr css pre post h hi hΓ hst hrd hbad hc
    have := MatchT.not hm
    rw [hr] at this
    exact look_transfer hs hX (.inr rfl) h hi hΓ hst hrd hbad this

/-- **White space is exchangeable** (notation.ws.in-tags, notation.ws.optional,
    notation.ws.line-terminators-in-tags): let the grammar match the first text of a `Swap`, with
    the forest `ts`, and let `_` or `__` match each of the replaced runs in it. Then the grammar
    matches the second text, with the same skeleton. -/
theorem transfer (hs : Swap segs) (hX : ExtRel segs X₁ X₂)
    (hX₁ : ExtSound External.mayBeEmpty (srcL segs) X₁) {Γ : Env} {ts : Forest}
    (h : MatchT visible (srcL segs) X₁ (.ref goal) 0 [] (some ((srcL segs).size, Γ, ts)))
    (hc : Covered segs 0 (srcL segs).size ts) :
    SameUpToWs (srcL segs) X₁ (srcR segs) X₂ := by
  obtain ⟨mid, post', ts₂, hp, hj, -, m, it, -⟩ := transfer_aux hs hX hX₁ h rfl false [] segs rfl
    rfl (by intro p hp; cases hp) (by simp) (by decide) (fun _ => by decide +kernel) hc
  have hall : mid = segs := by
    have h1 : (left segs).length = (left mid).length := by simpa [srcL] using hj
    exact (hs.split_unique (pre := mid) (post := post') hp (pre' := segs) (post' := []) (by simp)
      h1.symm).1
  subst hall
  have h2 : (right mid).length = (srcR mid).size := by simp [srcR]
  simp only [List.nil_append, right_nil, List.length_nil, h2] at m it
  exact ⟨_, ⟨Γ, ts, h, rfl⟩, ⟨Γ, ts₂, m, it.symm⟩⟩

end

end SvelteSyntax.Pkg00Front03
