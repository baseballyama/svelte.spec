/-
  Annex D.8 (SvelteStyle), work package 14-element-directives-11: `class:` and `style:` directives in the
  detection of unused selectors (sec-class-directive-css, sec-style-directive-css).

  `Provided` says which simple selectors a directive satisfies, whatever its value at runtime. `At` is a match
  of a whole complex selector that names the element that one of its relative selectors is compared with, so that
  "matches the element otherwise" can be said of an element anywhere in the complex selector. The theorems are
  about `pruneU` and `warnings` of package 17-styling-05, which the command `css-unused` runs.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling04
import SvelteStyle.Pkg17Styling05

namespace SvelteStyle.Pkg14ElementDirectives11

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05
open SvelteStyle.Pkg17Styling04 (amm)

/-! ## AttributeMightMatch -/

/-- A directive among the attributes `as` provides what the simple selector asks: `class:n` for `.n`
    (class.css), and `style:p` for every attribute selector on `style`, with every matcher, value and flags
    (style.css). A selector has a matcher exactly when it has a value (sec-style-sheet-abstract-syntax). -/
def Provided (as : List Attr) : Simple → Prop
  | .cls n => ∃ on, .classDir n on ∈ as
  | .attr name m v _ => m.isSome = v.isSome ∧ ciEq name "style" = true ∧ ∃ p, .styleDir p ∈ as
  | _ => False

/-- The attribute or directive is not a `class:` directive with another class name than `n` (class.css). -/
def notOther (n : String) : Attr → Bool
  | .classDir m _ => m == n
  | _ => true

/-- The attributes and directives without the `class:` directives whose class name is not `n` (class.css). -/
def withoutOther (n : String) (as : List Attr) : List Attr := as.filter (notOther n)

/-- **A `class:` directive does not make the element match a class selector with another name** (class.css):
    the answer of AttributeMightMatch for `.n` is the same without the `class:` directives of other names,
    however many there are, wherever they are and whatever the other attributes of the element. -/
theorem class_other (lits : List (String × JsPrim)) (n : String) (as : List Attr) :
    amm lits "class" (some n) (some .incl) false as =
      amm lits "class" (some n) (some .incl) false (withoutOther n as) := by
  have out : ∀ a, notOther n a = false → ∃ m on, a = .classDir m on ∧ m ≠ n := by
    intro a h
    cases a with
    | classDir m on => exact ⟨m, on, rfl, by simpa [notOther] using h⟩
    | _ => simp [notOther] at h
  have h1 : (withoutOther n as).any Attr.isSpread = as.any Attr.isSpread := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.any_cons, ← ih, withoutOther, List.filter_cons]
      cases h : notOther n a with
      | true => rw [ite_eq_left rfl, List.any_cons]; rfl
      | false => obtain ⟨m, on, rfl, _⟩ := out a h; rfl
  have h2 : ∀ pav, ammListP pav "class" (some n) (some .incl) false (withoutOther n as) =
      ammListP pav "class" (some n) (some .incl) false as := by
    intro pav
    clear h1
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [withoutOther, List.filter_cons]
      have ih' : ammListP pav "class" (some n) (some .incl) false (as.filter (notOther n)) = _ := ih
      cases h : notOther n a with
      | true =>
        rw [ite_eq_left rfl]
        cases a with
        | attr m v => cases v <;> simp only [ammListP, ih']
        | _ => simp only [ammListP, ih']
      | false =>
        obtain ⟨m, on, rfl, hm⟩ := out a h
        have hi : (some Matcher.incl != some Matcher.incl) = false := by decide
        rw [ite_eq_right (by simp), ih', ammListP]
        simp [hm, hi]
  unfold amm ammP
  rw [h1, h2]

section
variable {P : AParams} {env : Env}

/-- What a directive provides is accepted by RelativeSelectorMightApply (sec-relativeselectormightapply), in
    every rule and direction (class.css, style.css). -/
theorem provided_ok {lits : List (String × JsPrim)} (hP : P.pav = possibleValuesFixWith lits) {rc : RCtx}
    {x : TRef} {dir : Dir} {s : Simple} (h : Provided x.node.attrs s) : SimpleOk P env rc x dir s := by
  cases s with
  | cls n =>
    obtain ⟨on, h⟩ := h
    simp only [SimpleOk, basicOk, hP]
    exact Pkg17Styling04.class_directive lits _ n on h
  | attr name m v f =>
    obtain ⟨h1, h2, p, h3⟩ := h
    simp only [SimpleOk, basicOk, hP, Bool.or_eq_true]
    exact Or.inr (Pkg17Styling04.style_might lits _ name p v m _ h1 h2 h3)
  | _ => exact absurd h (by simp [Provided])

theorem provided_simple {as : List Attr} {s : Simple} (h : Provided as s) :
    s.isBareGlobal = false ∧ ∀ a, s ≠ .pc "global" (some a) := by
  cases s <;> simp_all [Provided, Simple.isBareGlobal]

theorem might_all (rc : RCtx) (i : Nat) (k : Option Comb) (C : List Simple) (x : TRef) (dir : Dir)
    (hC : noBlock C) (h : Might P env rc ⟨i, k, C⟩ x dir) : (∀ s ∈ C, SimpleOk P env rc x dir s) := by
  by_cases hg : loneGlobal ⟨i, k, C⟩
  · obtain ⟨a, ha⟩ := hg
    simp only at ha
    subst ha
    simp [SimpleOk]
  · rw [might_iff rc _ x dir hg] at h
    have : C.takeWhile (fun s => !s.isBareGlobal) = C := by
      clear h hg
      induction C with
      | nil => rfl
      | cons s C ih =>
        rw [List.takeWhile_cons_of_pos (p := fun s : Simple => !s.isBareGlobal) (by simp [hC s (by simp)]),
          ih (fun y hy => hC y (List.mem_cons_of_mem _ hy))]
    simpa only [this] using h

/-- **A compound selector with a simple selector that a directive provides** (class.css, style.css): it might
    match the element if the compound selector without this simple selector might. For every element, rule
    context, direction and place `A ++ s :: B` in the compound. -/
theorem might_provided {lits : List (String × JsPrim)} (hP : P.pav = possibleValuesFixWith lits) {rc : RCtx}
    {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple} {x : TRef} {dir : Dir} (hA : noBlock A) (hB : noBlock B)
    (hs : Provided x.node.attrs s) (h : Might P env rc ⟨i, k, A ++ B⟩ x dir) : Might P env rc ⟨i, k, A ++ s :: B⟩ x dir := by
  obtain ⟨h1, h2⟩ := provided_simple hs
  refine (might_split rc i k A B s x dir hA hB h1 (fun _ _ => h2)).mpr ⟨provided_ok hP hs, ?_⟩
  exact might_all rc i k (A ++ B) x dir (fun y hy => (List.mem_append.mp hy).elim (hA y) (hB y)) h

/-! ## A match of a complex selector, with the element of one relative selector -/

variable (P env)

/-- `p` is an element that the combinator `k` before an element `e` leads to (sec-applycombinator). -/
def Reach (k : Option Comb) (e p : TRef) : Prop :=
  match k with
  | some .desc => p ∈ ancestorElements e.ctx false
  | some .child => p ∈ ancestorElements e.ctx true
  | some .next => ∃ b, (Sib.el p, b) ∈ P.sib .bwd true e.ctx
  | some .sub => ∃ b, (Sib.el p, b) ∈ P.sib .bwd false e.ctx
  | _ => False

/-- ApplySelector (sec-applyselector) accepts the element `e` for the relative selectors `l₁ r l₂`, where `r` is
    compared with the element `x`: `r` might match `x`, what comes before `x` satisfies `l₁`, and the relative
    selectors after `r` lead from `x` to `e`. -/
inductive At (rc : RCtx) (l₁ : List Rel) (r : Rel) (x : TRef) : List Rel → TRef → Prop
  | here : Might P env rc r x .bwd → Before P env rc r.comb l₁ x → At rc l₁ r x [] x
  | step {l₂ q e p} : Might P env rc q e .bwd → Reach P q.comb e p → At rc l₁ r x l₂ p → At rc l₁ r x (l₂ ++ [q]) e

variable {P env}

theorem before_reach {rc : RCtx} {k : Option Comb} {l : List Rel} {e p : TRef} (h : Reach P k e p)
    (ha : Applies P env rc l p .bwd) : Before P env rc k l e := by
  unfold Reach at h
  unfold Before
  split at h
  · exact Or.inl ⟨p, h, ha⟩
  · exact Or.inl ⟨p, h, ha⟩
  · obtain ⟨b, h⟩ := h; exact Or.inl ⟨p, b, h, ha⟩
  · obtain ⟨b, h⟩ := h; exact Or.inl ⟨p, b, h, ha⟩
  · exact h.elim

/-- A match with a named element is a match (sec-applyselector). -/
theorem At.applies {rc : RCtx} {l₁ l₂ : List Rel} {r : Rel} {x e : TRef} (h : At P env rc l₁ r x l₂ e) :
    Applies P env rc (l₁ ++ r :: l₂) e .bwd := by
  induction h with
  | here h1 h2 => exact (applies_bwd rc l₁ r x).mpr ⟨h1, h2⟩
  | @step l₂ q e p h1 h2 _ ih =>
    have : l₁ ++ r :: (l₂ ++ [q]) = (l₁ ++ r :: l₂) ++ [q] := by simp
    rw [this]
    exact (applies_bwd rc _ q e).mpr ⟨h1, before_reach h2 ih⟩

/-- **What a match compares with a scoped relative selector** (sec-applyselector): if the relative selectors
    `l₁ r l₂` might match `e`, some element is compared with `r` (`At`), provided that `r` is not global for the
    matching and that no combinator after `r` is missing or `||`, which the analysis does not follow. So `At`
    leaves out no match. -/
theorem applies_at {rc : RCtx} {l₁ : List Rel} {r : Rel} (hg : ¬ Glob env rc r) : ∀ (n : Nat) {l₂ : List Rel} {e : TRef},
    l₂.length = n → (∀ q ∈ l₂, q.comb ≠ none ∧ q.comb ≠ some .column) →
    Applies P env rc (l₁ ++ r :: l₂) e .bwd → ∃ x, At P env rc l₁ r x l₂ e := by
  have hg' : r.isGlobal = false := by
    cases h : r.isGlobal with
    | false => rfl
    | true => exact absurd (glob_of_globalish (Or.inl h)) hg
  intro n
  induction n with
  | zero =>
    intro l₂ e hl _ h
    obtain rfl := List.length_eq_zero_iff.mp hl
    obtain ⟨h1, h2⟩ := (applies_bwd rc l₁ r e).mp h
    exact ⟨e, .here h1 h2⟩
  | succ n ih =>
    intro l₂ e hl hk h
    obtain ⟨l, q, rfl⟩ : ∃ l q, l₂ = l ++ [q] := by
      rcases List.eq_nil_or_concat l₂ with rfl | ⟨l, q, h⟩
      · simp at hl
      · exact ⟨l, q, by simpa using h⟩
    have ih := fun {p} => ih (l₂ := l) (e := p) (by simpa using hl) (fun x hx => hk x (List.mem_append_left _ hx))
    have hq := hk q (by simp)
    have : l₁ ++ r :: (l ++ [q]) = (l₁ ++ r :: l) ++ [q] := by simp
    rw [this] at h
    obtain ⟨h1, h2⟩ := (applies_bwd rc _ q e).mp h
    have hno : ¬ ∀ y ∈ l₁ ++ r :: l, Glob env rc y := fun h => hg (h r (by simp))
    have hone : ∀ y, l₁ ++ r :: l = [y] → y.isGlobal = true → False := by
      intro y hy hy'
      have : r ∈ l₁ ++ r :: l := by simp
      rw [hy, List.mem_singleton] at this
      rw [← this, hg'] at hy'; simp at hy'
    have key : ∃ p, Reach P q.comb e p ∧ Applies P env rc (l₁ ++ r :: l) p .bwd := by
      unfold Before at h2
      unfold Reach
      split at h2
      · rename_i hc; exact absurd hc hq.1
      · rename_i hc; exact absurd hc hq.2
      · rename_i hc; rw [hc]
        rcases h2 with ⟨p, hp, h⟩ | h
        · exact ⟨p, hp, h⟩
        · exact absurd h hno
      · rename_i hc; rw [hc]
        rcases h2 with ⟨p, hp, h⟩ | h
        · exact ⟨p, hp, h⟩
        · exact absurd h.2 hno
      · rename_i k h5 h3 h4 hc
        rw [hc] at hq ⊢
        rcases h2 with ⟨p, b, hp, h⟩ | ⟨y, b, hy, hy', _⟩ | h
        · refine ⟨p, ?_, h⟩
          cases k with
          | next => exact ⟨b, hp⟩
          | sub => exact ⟨b, hp⟩
          | desc => exact absurd rfl h3
          | child => exact absurd rfl h4
          | column => exact absurd rfl h5
        · exact (hone y hy hy').elim
        · exact absurd h.2 hno
    obtain ⟨p, hp, ha⟩ := key
    obtain ⟨x, hx⟩ := ih ha
    exact ⟨x, .step h1 hp hx⟩

/-- The match with the simple selector `s` in the relative selector that is compared with `x` follows from the match
    without it, if a directive of `x` provides `s` (class.css, style.css). -/
theorem At.provided {lits : List (String × JsPrim)} (hP : P.pav = possibleValuesFixWith lits) {rc : RCtx}
    {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple} (hA : noBlock A) (hB : noBlock B)
    {l₁ l₂ : List Rel} {x e : TRef} (hs : Provided x.node.attrs s) (h : At P env rc l₁ ⟨i, k, A ++ B⟩ x l₂ e) :
    At P env rc l₁ ⟨i, k, A ++ s :: B⟩ x l₂ e := by
  induction h with
  | here h1 h2 => exact .here (might_provided hP hA hB hs h1) h2
  | step h1 h2 _ ih => exact .step h1 h2 ih

end

/-! ## The warning css_unused_selector -/

section
variable {lits : List (String × JsPrim)} {sheet : List Item} {t : List Node}

/-- MatchingSelectors (sec-matchingselectors) keeps a relative selector `r` of `c` that is scoped (`keeps`) and has no
    `:root`, up to its combinator, so that it has a place among the relative selectors that are compared. -/
theorem scoped_place (env : Env) (rc : RCtx) (c : Cx) {r : Rel} (hr : r ∈ c.rels) (hk : keeps env r = true)
    (hroot : r.sels.any (Simple.isPC "root") = false) :
    ∃ l₁ k l₂, matchingSelectors env rc c = l₁ ++ ⟨r.id, k, r.sels⟩ :: l₂ := by
  obtain ⟨k, h⟩ := matching_keeps env rc c hr hk
  rw [rootHas_plain hroot] at h
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem h
  exact ⟨l₁, k, l₂, h⟩

/-- **A selector that matches otherwise is not reported** (class.css, style.css). Let `c` be a complex selector of a
    rule at any depth, in which the relative selector `A s B` has the simple selector `s`. If `c` without `s`
    matches an element `e` of the component, where `A B` is compared with an element `x` (`e` itself, or an
    ancestor or sibling that the combinators after it lead to), and a directive of `x` provides `s`, then `c` is
    used, is not reported, and `e` bears the scope. Whatever the other attributes of `x`, the value of the
    directive and the rest of the component and the style sheet. -/
theorem provided_not_reported {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {l₁ l₂ : List Rel} {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple}
    (hm : matchingSelectors (envOf sheet false) (sel :: rc) c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂)
    (hA : noBlock A) (hB : noBlock B) {x e : TRef} (he : e ∈ elements t) (hs : Provided x.node.attrs s)
    (h : At (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) l₁ ⟨i, k, A ++ B⟩ x l₂ e) :
    c.id ∈ (pruneU (AParams.fixZWith lits) sheet t).used ∧ c.id ∉ warnings (AParams.fixZWith lits) sheet t ∧
      e.id ∈ (pruneU (AParams.fixZWith lits) sheet t).els := by
  have ha := (h.provided (lits := lits) rfl hA hB hs).applies
  rw [← hm] at ha
  obtain ⟨h1, h2⟩ := (entry_marks (P := AParams.fixZWith lits) (t := t) hat hc).2.2 e he ha
  exact ⟨h1, not_reported h1, h2⟩

/-- **class.css, first half**: `provided_not_reported` for the class selector `.n` and an element with the directive
    `class:n`, whether or not its condition is true (`on`). -/
theorem class_not_reported {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {l₁ l₂ : List Rel} {i : Nat} {k : Option Comb} {A B : List Simple} {n : String}
    (hm : matchingSelectors (envOf sheet false) (sel :: rc) c = l₁ ++ ⟨i, k, A ++ .cls n :: B⟩ :: l₂)
    (hA : noBlock A) (hB : noBlock B) {x e : TRef} (he : e ∈ elements t) {on : Bool} (hd : .classDir n on ∈ x.node.attrs)
    (h : At (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) l₁ ⟨i, k, A ++ B⟩ x l₂ e) :
    c.id ∉ warnings (AParams.fixZWith lits) sheet t :=
  (provided_not_reported hat hc hm hA hB he ⟨on, hd⟩ h).2.1

/-- **style.css**: `provided_not_reported` for an attribute selector on `style` (in any letter case) with any matcher,
    value and flags, or none (`[style]`), and an element with a `style:` directive of any property. -/
theorem style_not_reported {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {l₁ l₂ : List Rel} {i : Nat} {k : Option Comb} {A B : List Simple} {name flags : String}
    {m : Option Matcher} {v : Option String} (hmv : m.isSome = v.isSome) (hn : lower name = "style")
    (hm : matchingSelectors (envOf sheet false) (sel :: rc) c = l₁ ++ ⟨i, k, A ++ .attr name m v flags :: B⟩ :: l₂)
    (hA : noBlock A) (hB : noBlock B) {x e : TRef} (he : e ∈ elements t) {p : String} (hd : .styleDir p ∈ x.node.attrs)
    (h : At (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) l₁ ⟨i, k, A ++ B⟩ x l₂ e) :
    c.id ∉ warnings (AParams.fixZWith lits) sheet t :=
  (provided_not_reported hat hc hm hA hB he
    ⟨hmv, by have : lower "style" = "style" := by decide +kernel
             simp [ciEq, hn, this], p, hd⟩ h).2.1

/-- A selector list entry that is only the simple selector `s`, such as `.n` or `[style*="color"]`, of a rule that is
    not nested: it is not reported if any element of the component has a directive that provides `s`, without any
    other condition on the element (class.css, style.css). -/
theorem alone_not_reported {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet [] sel block) {j i : Nat}
    {s : Simple} (hc : ⟨j, [⟨i, none, [s]⟩]⟩ ∈ sel) (hs : ∀ n a, s ≠ .pc n a)
    (hk : (envOf sheet false).globalLike ⟨i, none, [s]⟩ = false) {e : TRef} (he : e ∈ elements t)
    (h : Provided e.node.attrs s) : j ∉ warnings (AParams.fixZWith lits) sheet t := by
  have hr : ([s] : List Simple).any (Simple.isPC "root") = false := by
    cases s <;> simp_all [Simple.isPC]
  have hk' : keeps (envOf sheet false) ⟨i, none, [s]⟩ = true := by
    have h1 : (⟨i, none, [s]⟩ : Rel).startsBlock = false := by
      cases s <;> simp_all [Rel.startsBlock, Simple.isBareGlobal]
    have h2 : (⟨i, none, [s]⟩ : Rel).isGlobal = false := by
      cases s <;> simp_all [Rel.isGlobal, selsGlobal]
    simp [keeps, hk, h1, h2]
  have hm : matchingSelectors (envOf sheet false) [sel] ⟨j, [⟨i, none, [s]⟩]⟩ = [⟨i, none, [s]⟩] := by
    have h0 : truncate (envOf sheet false) ⟨0, []⟩ = [] := rfl
    unfold matchingSelectors
    simp [truncate_step (envOf sheet false) 0 j ⟨i, none, [s]⟩ [], h0, hk', rootHas_plain (env := envOf sheet false) (r := ⟨i, none, [s]⟩) hr]
  refine (provided_not_reported (l₁ := []) (l₂ := []) (A := []) (B := []) hat hc hm (by simp [noBlock])
    (by simp [noBlock]) he h (.here ?_ (by simp [Before]))).2.1
  refine (might_iff _ _ _ _ ?_).mpr (by simp)
  rintro ⟨a, ha⟩; simp at ha

/-! ### Arguments of `:is(...)` and `:where(...)` -/

theorem used_app (a b : Marks) : (a ++ b).used = a.used ++ b.used := rfl

/-- A simple selector that allows the element by itself lets RelativeSelectorMightApply go on with the rest, and
    the marks of the rest are kept (step 1 of sec-relativeselectormightapply). -/
theorem simples_go (P : AParams) (env : Env) (n : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) (s : Simple)
    (hb : s.isBareGlobal = false) (hg : r.sels.length = 1 → ∀ a, s ≠ .pc "global" (some a))
    (h : (simplesApplyP P env (n + 1) r rc e dir [s]).1 = true) (ss : List Simple) :
    ∀ i ∈ (simplesApplyP P env n r rc e dir ss).2.used, i ∈ (simplesApplyP P env (n + 1) r rc e dir (s :: ss)).2.used := by
  intro i hi
  have some_ : ∀ (l : List (Bool × Marks)) (x y : Bool × Marks), (someOf l x).1 = true → i ∈ y.2.used →
      i ∈ (someOf l y).2.used := by
    intro l x y h hy
    unfold someOf at h ⊢
    split at h
    · rename_i hl
      simp only [hl, ↓reduceIte, used_app, List.mem_append]
      exact Or.inr hy
    · simp at h
  by_cases hsp : special s = false
  · rw [simples_basic P env n r rc e dir _ s hsp] at h ⊢
    split at h
    · rename_i hok; rw [ite_eq_left hok]; exact hi
    · simp at h
  · cases s with
    | pc x a =>
      cases a with
      | none =>
        obtain rfl : x = "global" := by simpa [special] using hsp
        simp [Simple.isBareGlobal] at hb
      | some a =>
        simp only [special, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hsp
        rcases hsp with (((rfl | rfl) | rfl) | rfl) | rfl
        · rw [simples_has] at h ⊢; exact some_ _ _ _ h hi
        · have hlen : ¬ r.sels.length = 1 := fun h' => hg h' a rfl
          rw [simples_global, ite_eq_right hlen]; exact hi
        · rw [simples_not]; exact List.mem_append_right _ hi
        all_goals
          rw [simples_is _ _ _ _ _ _ _ _ _ (by simp)] at h ⊢; exact some_ _ _ _ h hi
    | nest =>
      match rc with
      | [] => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; exact hi
      | [_] => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; exact hi
      | q :: parent :: prc => rw [simples_nest] at h ⊢; exact some_ _ _ _ h hi
    | _ => simp [special] at hsp

theorem collect_used {rs : List (Bool × Marks)} {x : Bool × Marks} {i : Nat} (hx : x ∈ rs) (hi : i ∈ x.2.used) :
    i ∈ (collect rs).used := by
  unfold collect
  exact foldl_of Marks.used _ i (fun acc x h => by rw [used_app]; exact List.mem_append_left _ h)
    x (fun acc => by rw [used_app]; exact List.mem_append_right _ hi) _ hx _

/-- The analysis keeps the marks `i` of an argument `c` of `:is(a)` or `:where(a)` if the simple selectors `A` before the
    pseudo-class allow the element (step 1.d of sec-relativeselectormightapply). -/
theorem simples_argument (P : AParams) (env : Env) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) {y : String}
    (hy : y = "is" ∨ y = "where") {a : List Cx} {c : Cx} (hc : c ∈ a) {i : Nat}
    (hi : ∀ n, selCost rc (truncate env c) ≤ n → i ∈ (argRes P env n rc e c).2.used) (B : List Simple) :
    ∀ (A : List Simple) (n : Nat), cmpCost rc (A ++ .pc y (some a) :: B) ≤ n → noBlock A →
      (r.sels.length = 1 → A = []) → (∀ s ∈ A, SimpleOk P env rc e dir s) →
      i ∈ (simplesApplyP P env n r rc e dir (A ++ .pc y (some a) :: B)).2.used := by
  intro A
  induction A with
  | nil =>
    intro n hn _ _ _
    simp only [List.nil_append] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by simp only [cmpCost] at hn; omega⟩
    rw [simples_is _ _ _ _ _ _ _ _ _ hy]
    have h1 := cL_mem (rCost rc.tail) (gCost rc) hc
    have h2 := cR_truncate (rCost rc.tail) (gCost rc) env c
    have h4 := hi n (by simp only [cmpCost, cT, cS] at hn; rw [selCost]; omega)
    have h5 : i ∈ (collect (a.map (argRes P env n rc e))).used := collect_used (List.mem_map.mpr ⟨c, hc, rfl⟩) h4
    unfold someOf
    split
    · rw [used_app]; exact List.mem_append_left _ h5
    · exact h5
  | cons s A ih =>
    intro n hn hb hl hA
    obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by simp only [cmpCost] at hn; omega⟩
    have hlen : r.sels.length ≠ 1 := fun h => by simpa using hl h
    simp only [List.cons_append] at hn ⊢
    have h1 : cmpCost rc [s] ≤ n + 1 := by simp only [cmpCost, cT] at hn ⊢; omega
    have h2 : cmpCost rc (A ++ .pc y (some a) :: B) ≤ n := by simp only [cmpCost, cT] at hn ⊢; omega
    refine simples_go P env n r rc e dir s (hb s (by simp)) (fun h => absurd h hlen) ?_ _ _
      (ih n h2 (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (fun h => absurd h hlen) (fun x hx => hA x (List.mem_cons_of_mem _ hx)))
    refine (simples_iff r rc e dir [s] (fun h => absurd h hlen) (n + 1) h1).mpr ?_
    intro x hx
    have := (List.takeWhile_sublist _).subset hx
    rw [List.mem_singleton] at this
    rw [this]; exact hA s (by simp)

/-- The marks of the comparison of the last relative selector with the element are kept (step 2.c of
    sec-applyselector), and so are those of ApplySelector for the rest and an element that the combinator leads to, if
    the last relative selector might match (sec-applycombinator). -/
theorem marks_bwd (P : AParams) (env : Env) (rc : RCtx) (l : List Rel) (r : Rel) (e : TRef) (i : Nat) :
    (i ∈ (mightApplyP P env (1 + cmpCost rc r.sels) r rc e .bwd).2.used → i ∈ (applyC P env rc (l ++ [r]) e .bwd).2.used) ∧
    ∀ p, Might P env rc r e .bwd → Reach P r.comb e p → i ∈ (applyC P env rc l p .bwd).2.used →
      i ∈ (applyC P env rc (l ++ [r]) e .bwd).2.used := by
  have hc : selCost rc (l ++ [r]) = selCost rc l + (4 + cT (rCost rc.tail) (gCost rc) r.sels) := by
    simp only [selCost, cR_append, cR_cons, cR]; omega
  obtain ⟨n, hn⟩ : ∃ n, selCost rc (l ++ [r]) = n + 1 + 1 := ⟨selCost rc (l ++ [r]) - 2, by omega⟩
  have hlen : (l ++ [r]).length = l.length + 1 := by simp
  have hget : (l ++ [r])[l.length]? = some r := by simp
  have hsl := (slice (P := P) (env := env) (n + 1) (l ++ [r]) l 0 l.length 0 l.length (by simp) (Nat.le_refl _)
    (by simp [range]) rc .bwd).2 r e
  have hm := (all_stable P env (n + 1) (1 + cmpCost rc r.sels)).2.2.1 r rc e .bwd (by simp only [cmpCost]; omega) (Nat.le_refl _)
  have key : (applyC P env rc (l ++ [r]) e .bwd).2.used = (mightApplyP P env (n + 1) r rc e .bwd).2.used ++
      (if (mightApplyP P env (n + 1) r rc e .bwd).1 then applyCombinatorP P env (n + 1) r l 0 l.length rc e .bwd
        else (false, {})).2.used := by
    unfold applyC
    rw [hn, applySelectorP.eq_def, hlen]
    have h0 : ¬ l.length + 1 ≤ 0 := by omega
    simp only [Nat.add_sub_cancel, hget, Option.getD_some, hsl, h0, ↓reduceIte, used_app]
    split <;> simp <;> split <;> rfl
  rw [key]
  constructor
  · intro h; rw [hm]; exact List.mem_append_left _ h
  · intro p h1 h2 h3
    refine List.mem_append_right _ ?_
    rw [hm, ite_eq_left (show (mightApplyP P env (1 + cmpCost rc r.sels) r rc e .bwd).1 = true from h1)]
    rw [← apply_fuel (n := n) (by omega)] at h3
    obtain ⟨j, comb, ss⟩ := r
    unfold Reach at h2
    rw [applyCombinatorP.eq_def]
    cases comb with
    | none => exact h2.elim
    | some k =>
      cases k with
      | column => exact h2.elim
      | desc | child =>
        exact collect_used (List.mem_map.mpr ⟨p, h2, rfl⟩) h3
      | next | sub =>
        obtain ⟨b, h2⟩ := h2
        exact collect_used (List.mem_map.mpr ⟨_, h2, rfl⟩) h3

theorem marks_here (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (c : Cx) (hc : c ∈ sel) (e : TRef) (he : e ∈ els) (i : Nat)
    (hi : i ∈ (applySelectorP P env fuel (matchingSelectors env (sel :: rc) c) (sel :: rc) e .bwd 0
      (matchingSelectors env (sel :: rc) c).length).2.used) : ∀ items : List Item, (sel, block) ∈ rulesIn items →
    i ∈ (pruneItemsP P env fuel els rc items).used
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block' :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [pruneItemsP]
    rcases h with h | h
    · cases h
      rw [used_app, used_app, List.mem_append, List.mem_append]
      left; left
      refine foldl_of Marks.used _ i ?_ c ?_ sel hc _
      · intro acc c' hz
        apply foldl_mono Marks.used
        · intro acc' y hz'
          simp only [used_app, List.mem_append]
          exact Or.inl (Or.inl hz')
        · rw [used_app, List.mem_append]; exact Or.inl hz
      · intro acc
        refine foldl_of Marks.used _ i ?_ e ?_ els he _
        · intro acc' y hz'
          simp only [used_app, List.mem_append]
          exact Or.inl (Or.inl hz')
        · intro acc'
          simp only [used_app, List.mem_append]
          exact Or.inl (Or.inr hi)
    · exact List.mem_append_right _ (marks_here P env fuel els rc sel block c hc e he i hi is h)
  | .at n p (some b) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [pruneItemsP]
    rcases h with h | h
    · split at h
      · simp at h
      · exact List.mem_append_left _ (marks_here P env fuel els rc sel block c hc e he i hi b h)
    · exact List.mem_append_right _ (marks_here P env fuel els rc sel block c hc e he i hi is h)
  | .at n p none :: is, h => by
    simp only [rulesIn] at h; simp only [pruneItemsP]; exact marks_here P env fuel els rc sel block c hc e he i hi is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h; simp only [pruneItemsP]; exact marks_here P env fuel els rc sel block c hc e he i hi is h

theorem marks_at (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) {rc rc' : RCtx} {items block : List Item}
    {sel : List Cx} (h : RuleAt rc items rc' sel block) (c : Cx) (hc : c ∈ sel) (e : TRef) (he : e ∈ els) (i : Nat)
    (hi : i ∈ (applySelectorP P env fuel (matchingSelectors env (sel :: rc') c) (sel :: rc') e .bwd 0
      (matchingSelectors env (sel :: rc') c).length).2.used) : i ∈ (pruneItemsP P env fuel els rc items).used := by
  induction h with
  | here h => exact marks_here P env fuel els _ _ _ c hc e he i hi _ h
  | nested h hg _ ih => exact (prune_nested P env fuel els _ _ _ hg _ h).2 _ (ih hc hi)

/-! ### Directives behind pseudo-classes and nesting selectors, at any depth -/

section
variable (P : AParams) (env : Env)

/-- `p` is an element that the combinator `k` after an element `e` leads to (sec-applycombinator, ~forward~). -/
def ReachF (k : Option Comb) (e p : TRef) : Prop :=
  match k with
  | some .desc => p ∈ descendantElements e false
  | some .child => p ∈ descendantElements e true
  | some .next => ∃ b, (Sib.el p, b) ∈ P.sib .fwd true e.ctx
  | some .sub => ∃ b, (Sib.el p, b) ∈ P.sib .fwd false e.ctx
  | _ => False

/-- The combinator of the first relative selector of `l r ...`, where `k` is that of `r`. -/
def headComb (l : List Rel) (k : Option Comb) : Option Comb :=
  match l with
  | [] => k
  | q :: _ => q.comb

/-- `At` for ApplySelector ~forward~ (sec-applyselector), as in the arguments of `:has(...)`: the relative selectors
    `l₁ r l₂` are accepted from the element `e` on, where `r` is compared with the element `x`. -/
inductive Fwd (rc : RCtx) (r : Rel) (x : TRef) (l₂ : List Rel) : List Rel → TRef → Prop
  | here : Might P env rc r x .fwd → (∀ q l', l₂ = q :: l' → After P env rc q.comb l₂ x) → Fwd rc r x l₂ [] x
  | step {l₁ q e p} : Might P env rc q e .fwd → ReachF P (headComb l₁ r.comb) e p → Fwd rc r x l₂ l₁ p →
      Fwd rc r x l₂ (q :: l₁) e

/-- The simple selector `s` allows the element `e` because of directives (class.css, style.css), directly or in
    arguments and parent rules at any depth: a directive of `e` provides `s` (`Provided`); or `s` is `:is(a)`,
    `:where(a)`, `:has(a)` or `&` in a nested rule, and an argument or a selector of the parent rule matches from
    `e` when one simple selector `s'` is left out, where the compound selector of `s'` is compared with an element
    that `s'` allows because of directives. -/
inductive Sat : RCtx → TRef → Dir → Simple → Prop
  | provided {rc e dir s} : Provided e.node.attrs s → Sat rc e dir s
  | isWhere {rc e dir y a c l₁ l₂ i k A B s x} : y = "is" ∨ y = "where" → c ∈ a →
      truncate env c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂ → noBlock A → noBlock B → Sat rc x .bwd s →
      At P env rc l₁ ⟨i, k, A ++ B⟩ x l₂ e → Sat rc e dir (.pc y (some a))
  | has {rc e dir a c l₁ l₂ i k A B s x p} : c ∈ a →
      truncate env c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂ → noBlock A → noBlock B → Sat rc x .fwd s →
      ReachF P (some ((headComb l₁ k).getD .desc)) e p → Fwd P env rc ⟨i, k, A ++ B⟩ x l₂ l₁ p →
      Sat rc e dir (.pc "has" (some a))
  | hasSelf {rc e dir a c l₁ l₂ i k A B s x} : InGlobalContext env rc → c ∈ a →
      truncate env c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂ → noBlock A → noBlock B → Sat rc x .fwd s →
      Fwd P env rc ⟨i, k, A ++ B⟩ x l₂ l₁ e → Sat rc e dir (.pc "has" (some a))
  | nest {q parent prc e c l₁ l₂ i k A B s x} : c ∈ parent →
      matchingSelectors env (parent :: prc) c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂ → noBlock A → noBlock B →
      Sat (parent :: prc) x .bwd s → At P env (parent :: prc) l₁ ⟨i, k, A ++ B⟩ x l₂ e →
      Sat (q :: parent :: prc) e .bwd .nest
  | nestFwd {q parent prc e c l₁ l₂ i k A B s x} : c ∈ parent →
      matchingSelectors env (parent :: prc) c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂ → noBlock A → noBlock B →
      Sat (parent :: prc) x .fwd s → Fwd P env (parent :: prc) ⟨i, k, A ++ B⟩ x l₂ l₁ e →
      Sat (q :: parent :: prc) e .fwd .nest

variable {P env}

theorem after_reach {rc : RCtx} {k : Option Comb} {l : List Rel} {e p : TRef} (h : ReachF P k e p)
    (ha : Applies P env rc l p .fwd) : After P env rc k l e := by
  unfold ReachF at h
  unfold After
  split at h
  · exact ⟨p, h, ha⟩
  · exact ⟨p, h, ha⟩
  · obtain ⟨b, h⟩ := h; exact Or.inl ⟨p, b, h, ha⟩
  · obtain ⟨b, h⟩ := h; exact Or.inl ⟨p, b, h, ha⟩
  · exact h.elim

/-- A match with a named element is a match (sec-applyselector). -/
theorem Fwd.applies {rc : RCtx} {l₁ l₂ : List Rel} {r : Rel} {x e : TRef} (h : Fwd P env rc r x l₂ l₁ e) :
    Applies P env rc (l₁ ++ r :: l₂) e .fwd := by
  induction h with
  | here h1 h2 => exact (applies_fwd rc l₂ r x).mpr ⟨h1, h2⟩
  | @step l₁ q e p h1 h2 _ ih =>
    refine (applies_fwd rc (l₁ ++ r :: l₂) q e).mpr ⟨h1, fun q' l' heq => ?_⟩
    have hc : q'.comb = headComb l₁ r.comb := by
      cases l₁ with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; rw [← heq.1]; rfl
      | cons a l => simp only [List.cons_append, List.cons.injEq] at heq; rw [← heq.1]; rfl
    rw [hc]
    exact after_reach h2 ih

/-- A simple selector that the element allows does not prevent a match of the compound selector
    (sec-relativeselectormightapply). -/
theorem might_add {rc : RCtx} {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple} {x : TRef} {dir : Dir}
    (hA : noBlock A) (hB : noBlock B) (h1 : s.isBareGlobal = false) (h2 : ∀ a, s ≠ .pc "global" (some a))
    (hs : SimpleOk P env rc x dir s) (h : Might P env rc ⟨i, k, A ++ B⟩ x dir) : Might P env rc ⟨i, k, A ++ s :: B⟩ x dir := by
  refine (might_split rc i k A B s x dir hA hB h1 (fun _ _ => h2)).mpr ⟨hs, ?_⟩
  exact might_all rc i k (A ++ B) x dir (fun y hy => (List.mem_append.mp hy).elim (hA y) (hB y)) h

theorem At.add {rc : RCtx} {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple} (hA : noBlock A) (hB : noBlock B)
    (h1 : s.isBareGlobal = false) (h2 : ∀ a, s ≠ .pc "global" (some a)) {l₁ l₂ : List Rel} {x e : TRef}
    (hs : SimpleOk P env rc x .bwd s) (h : At P env rc l₁ ⟨i, k, A ++ B⟩ x l₂ e) :
    At P env rc l₁ ⟨i, k, A ++ s :: B⟩ x l₂ e := by
  induction h with
  | here h3 h4 => exact .here (might_add hA hB h1 h2 hs h3) h4
  | step h3 h4 _ ih => exact .step h3 h4 ih

theorem Fwd.add {rc : RCtx} {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple} (hA : noBlock A) (hB : noBlock B)
    (h1 : s.isBareGlobal = false) (h2 : ∀ a, s ≠ .pc "global" (some a)) {l₁ l₂ : List Rel} {x e : TRef}
    (hs : SimpleOk P env rc x .fwd s) (h : Fwd P env rc ⟨i, k, A ++ B⟩ x l₂ l₁ e) :
    Fwd P env rc ⟨i, k, A ++ s :: B⟩ x l₂ l₁ e := by
  induction h with
  | here h3 h4 => exact .here (might_add hA hB h1 h2 hs h3) h4
  | step h3 h4 _ ih => exact .step h3 h4 ih

theorem Sat.simple {rc : RCtx} {e : TRef} {dir : Dir} {s : Simple} (h : Sat P env rc e dir s) :
    s.isBareGlobal = false ∧ ∀ a, s ≠ .pc "global" (some a) := by
  cases h with
  | provided h => exact provided_simple h
  | isWhere hy => rcases hy with rfl | rfl <;> simp [Simple.isBareGlobal]
  | _ => simp [Simple.isBareGlobal]

/-- **What directives satisfy is accepted, at any depth** (class.css, style.css): RelativeSelectorMightApply
    (sec-relativeselectormightapply) accepts the element for a simple selector that it satisfies because of
    directives (`Sat`), through any arguments of `:is(...)`, `:where(...)` and `:has(...)` and any parent rules. -/
theorem Sat.ok {lits : List (String × JsPrim)} (hP : P.pav = possibleValuesFixWith lits) {rc : RCtx} {e : TRef} {dir : Dir}
    {s : Simple} (h : Sat P env rc e dir s) : SimpleOk P env rc e dir s := by
  induction h with
  | provided h => exact provided_ok hP h
  | isWhere hy hc ht hA hB hs h ih =>
    have ha := (h.add hA hB hs.simple.1 hs.simple.2 ih).applies
    rw [← ht] at ha
    rcases hy with rfl | rfl <;> simpa [SimpleOk] using ⟨_, hc, Or.inr (Or.inl ha)⟩
  | @has rc e dir a c l₁ l₂ i k A B s x p hc ht hA hB hs hr h ih =>
    have ha := after_reach hr (h.add hA hB hs.simple.1 hs.simple.2 ih).applies
    have hok : HasOk P env rc e c := by
      unfold HasOk
      rw [ht]
      cases l₁ with
      | nil => exact Or.inr ha
      | cons q l => exact Or.inr ha
    simpa [SimpleOk] using ⟨_, hc, hok⟩
  | @hasSelf rc e dir a c l₁ l₂ i k A B s x hg hc ht hA hB hs h ih =>
    have ha := (h.add hA hB hs.simple.1 hs.simple.2 ih).applies
    have hok : HasOk P env rc e c := by
      unfold HasOk
      rw [ht]
      cases l₁ with
      | nil => exact Or.inl ⟨hg, ha⟩
      | cons q l => exact Or.inl ⟨hg, ha⟩
    simpa [SimpleOk] using ⟨_, hc, hok⟩
  | nest hc ht hA hB hs h ih =>
    have ha := (h.add hA hB hs.simple.1 hs.simple.2 ih).applies
    rw [← ht] at ha
    exact ⟨_, hc, Or.inl ha⟩
  | nestFwd hc ht hA hB hs h ih =>
    have ha := (h.add hA hB hs.simple.1 hs.simple.2 ih).applies
    rw [← ht] at ha
    exact ⟨_, hc, Or.inl ha⟩

end

/-- **Directives in arguments and parent rules** (class.css, style.css): `provided_not_reported` for a simple selector
    `s` that directives satisfy at any depth (`Sat`), such as `:has(> .n)`, `:is([style] b, .n)`, or `&` in a rule
    nested in `.n { }`. A nested selector without `&` has it before it in MatchingSelectors (sec-matchingselectors),
    so that `b` in `.n { b { } }` is covered too, with nothing else in the compound selector (`A` and `B` empty). -/
theorem satisfied_not_reported {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {l₁ l₂ : List Rel} {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple}
    (hm : matchingSelectors (envOf sheet false) (sel :: rc) c = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂)
    (hA : noBlock A) (hB : noBlock B) {x e : TRef} (he : e ∈ elements t)
    (hs : Sat (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) x .bwd s)
    (h : At (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) l₁ ⟨i, k, A ++ B⟩ x l₂ e) :
    c.id ∈ (pruneU (AParams.fixZWith lits) sheet t).used ∧ c.id ∉ warnings (AParams.fixZWith lits) sheet t ∧
      e.id ∈ (pruneU (AParams.fixZWith lits) sheet t).els := by
  have ha := (h.add hA hB hs.simple.1 hs.simple.2 (hs.ok (lits := lits) rfl)).applies
  rw [← hm] at ha
  obtain ⟨h1, h2⟩ := (entry_marks (P := AParams.fixZWith lits) (t := t) hat hc).2.2 e he ha
  exact ⟨h1, not_reported h1, h2⟩

/-! ### Arguments that are reported by themselves -/

section
variable (P : AParams) (env : Env)

/-- The relative selectors `l₂` lead from the element `e` back to the element `x` (sec-applyselector): what `At` asks of
    the relative selectors after the one that is compared with `x`. -/
inductive Down (rc : RCtx) (x : TRef) : List Rel → TRef → Prop
  | here : Down rc x [] x
  | step {l₂ q e p} : Might P env rc q e .bwd → Reach P q.comb e p → Down rc x l₂ p → Down rc x (l₂ ++ [q]) e

/-- The analysis of the relative selectors `l` from the element `e` compares the element `x` with the argument `c` of an
    `:is(...)` or `:where(...)` (sec-applyselector, step 1.d of sec-relativeselectormightapply): the relative selectors
    after the one with the pseudo-class lead to `x`, and the simple selectors `A` before the pseudo-class allow it.
    `deep`: the same in an argument `c₁`, at any depth. -/
inductive Walk (rc : RCtx) (c : Cx) (x : TRef) : List Rel → TRef → Prop
  | arg {e l₁ l₂ j k A B y a} : y = "is" ∨ y = "where" → Down P env rc x l₂ e → noBlock A →
      (∀ s ∈ A, SimpleOk P env rc x .bwd s) → c ∈ a → Walk rc c x (l₁ ++ ⟨j, k, A ++ .pc y (some a) :: B⟩ :: l₂) e
  | deep {e l₁ l₂ j k A B y a c₁ z} : y = "is" ∨ y = "where" → Down P env rc z l₂ e → noBlock A →
      (∀ s ∈ A, SimpleOk P env rc z .bwd s) → c₁ ∈ a → Walk rc c x (truncate env c₁) z →
      Walk rc c x (l₁ ++ ⟨j, k, A ++ .pc y (some a) :: B⟩ :: l₂) e

variable {P env}

theorem Down.marks {rc : RCtx} {x e : TRef} {l₂ : List Rel} (h : Down P env rc x l₂ e) (l₁ : List Rel) (r : Rel) (i : Nat)
    (hi : i ∈ (mightApplyP P env (1 + cmpCost rc r.sels) r rc x .bwd).2.used) :
    i ∈ (applyC P env rc (l₁ ++ r :: l₂) e .bwd).2.used := by
  induction h with
  | here => exact (marks_bwd P env rc l₁ r x i).1 hi
  | @step l₂ q e p h1 h2 _ ih =>
    have : l₁ ++ r :: (l₂ ++ [q]) = (l₁ ++ r :: l₂) ++ [q] := by simp
    rw [this]
    exact (marks_bwd P env rc _ q e i).2 p h1 h2 ih

theorem argRes_marks {rc : RCtx} {c : Cx} {x : TRef} {i : Nat}
    (h : i ∈ (applyC P env rc (truncate env c) x .bwd).2.used ∨ (i = c.id ∧ Applies P env rc (truncate env c) x .bwd)) :
    ∀ n, selCost rc (truncate env c) ≤ n → i ∈ (argRes P env n rc x c).2.used := by
  intro n hn
  have hne : (truncate env c).isEmpty = false := by
    cases ht : truncate env c with
    | cons => rfl
    | nil =>
      rw [ht] at h
      rcases h with h | h
      · simp [applyC, selCost, cR, applySelectorP] at h
      · exact absurd h.2 (applies_nil _ _ _)
  unfold argRes
  simp only [hne, Bool.false_eq_true, ↓reduceIte, apply_fuel hn]
  rcases h with h | ⟨rfl, h⟩
  · split
    · rw [used_app]; exact List.mem_append_left _ h
    · split
      · rw [used_app]; exact List.mem_append_left _ h
      · exact h
  · rw [ite_eq_left (show (applyC P env rc (truncate env c) x .bwd).1 = true from h), used_app]
    exact List.mem_append_right _ (by simp)

/-- An argument to which the analysis gets is marked as used if it might match the element
    (step 1.d of sec-relativeselectormightapply). -/
theorem Walk.marks {rc : RCtx} {c : Cx} {x e : TRef} {l : List Rel} (h : Walk P env rc c x l e)
    (hm : Applies P env rc (truncate env c) x .bwd) : c.id ∈ (applyC P env rc l e .bwd).2.used := by
  have go : ∀ {e z : TRef} {l₁ l₂ : List Rel} {j : Nat} {k : Option Comb} {A B : List Simple} {y : String} {a : List Cx} {c₁ : Cx},
      (y = "is" ∨ y = "where") → Down P env rc z l₂ e → noBlock A → (∀ s ∈ A, SimpleOk P env rc z .bwd s) → c₁ ∈ a →
      (∀ n, selCost rc (truncate env c₁) ≤ n → c.id ∈ (argRes P env n rc z c₁).2.used) →
      c.id ∈ (applyC P env rc (l₁ ++ ⟨j, k, A ++ .pc y (some a) :: B⟩ :: l₂) e .bwd).2.used := by
    intro e z l₁ l₂ j k A B y a c₁ hy hd hA hok hc hi
    refine hd.marks l₁ _ _ ?_
    rw [Nat.add_comm, mightApplyP]
    refine simples_argument _ _ _ _ _ _ hy hc hi B A _ (Nat.le_refl _) hA ?_ hok
    intro h
    simp only [List.length_append, List.length_cons] at h
    exact List.length_eq_zero_iff.mp (by omega)
  induction h with
  | arg hy hd hA hok hc => exact go hy hd hA hok hc (argRes_marks (Or.inr ⟨rfl, hm⟩))
  | deep hy hd hA hok hc _ ih => exact go hy hd hA hok hc (argRes_marks (Or.inl ih))

end

/-- **The arguments of `:is(...)` and `:where(...)`** (class.css, style.css), which are reported by themselves
    (css.unused.in-is), at any depth and in any relative selector of a selector `c` of a rule at any depth: an argument
    `c'` in which the relative selector `A s B` has the simple selector `s` is used and not reported if `c'` without `s`
    matches an element `z`, where `A B` is compared with an element `x` that `s` allows because of directives, and the
    analysis of `c` from an element `e` of the component compares `z` with `c'` (`Walk`). Whether the rest of `c`
    matches does not matter. -/
theorem argument_not_reported {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {e z : TRef} (he : e ∈ elements t) {c' : Cx}
    (hw : Walk (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) c' z
      (matchingSelectors (envOf sheet false) (sel :: rc) c) e)
    {l₁ l₂ : List Rel} {i : Nat} {k : Option Comb} {A B : List Simple} {s : Simple}
    (hm : truncate (envOf sheet false) c' = l₁ ++ ⟨i, k, A ++ s :: B⟩ :: l₂) (hA : noBlock A) (hB : noBlock B)
    {x : TRef} (hs : Sat (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) x .bwd s)
    (h : At (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) l₁ ⟨i, k, A ++ B⟩ x l₂ z) :
    c'.id ∈ (pruneU (AParams.fixZWith lits) sheet t).used ∧ c'.id ∉ warnings (AParams.fixZWith lits) sheet t := by
  have ha := (h.add hA hB hs.simple.1 hs.simple.2 (hs.ok (lits := lits) rfl)).applies
  rw [← hm] at ha
  have hcost := Nat.le_trans (matching_cost (env := envOf sheet false) (rc := rc) hc) (ruleAt_cost hat)
  have hu : c'.id ∈ (pruneU (AParams.fixZWith lits) sheet t).used := by
    refine List.mem_append_left _ (marks_at _ _ (itemsCost [] sheet) _ hat c hc e he _ ?_)
    rw [apply_fuel hcost]
    exact hw.marks ha
  exact ⟨hu, not_reported hu⟩

/-! ### Class selectors with another name -/

/-- The combinators of a complex selector that the analysis follows: no `||`, and one before each relative selector
    but the first (sec-applycombinator). -/
def Linked (l : List Rel) : Prop := (∀ q ∈ l, q.comb ≠ some .column) ∧ ∀ q ∈ l.tail, q.comb ≠ none

instance (l : List Rel) : Decidable (Linked l) := inferInstanceAs (Decidable (_ ∧ _))

theorem Linked.after {l₁ l₂ : List Rel} {r : Rel} (h : Linked (l₁ ++ r :: l₂)) :
    ∀ q ∈ l₂, q.comb ≠ none ∧ q.comb ≠ some .column := by
  intro q hq
  refine ⟨h.2 q ?_, h.1 q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))⟩
  cases l₁ with
  | nil => exact hq
  | cons a l => exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)

theorem rootHas_comb (env : Env) (r : Rel) : (rootHas env r).comb = r.comb := by unfold rootHas; split <;> rfl

theorem linked_truncate (env : Env) {c : Cx} (h : Linked c.rels) : Linked (truncate env c) := by
  obtain ⟨i, rels⟩ := c
  rw [truncate_eq]
  split
  · exact ⟨by simp, by simp⟩
  · rename_i m _
    constructor
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      rw [rootHas_comb]; exact h.1 x (List.mem_of_mem_take hx)
    · intro q hq
      rw [← List.map_tail] at hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      rw [rootHas_comb]
      refine h.2 x ?_
      cases rels with
      | nil => simp at hx
      | cons a l => simpa using List.mem_of_mem_take (by simpa using hx)

theorem linked_matching (env : Env) (rc : RCtx) {c : Cx} (h : Linked c.rels) : Linked (matchingSelectors env rc c) := by
  have ht := linked_truncate env h
  unfold matchingSelectors
  simp only
  split
  · split
    · rename_i r rs heq
      rw [heq] at ht
      constructor
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp [nestRel]
        rcases List.mem_cons.mp hq with rfl | hq
        · have := ht.1 r (by simp)
          cases hr : r.comb <;> simp_all
        · exact ht.1 q (List.mem_cons_of_mem _ hq)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · cases hr : r.comb <;> simp
        · exact ht.2 q hq
    · exact ⟨by simp, by simp⟩
  · exact ht

/-- The element that is compared with a relative selector is an element of the component (sec-applyselector). -/
theorem At.mem {P : AParams} {env : Env} (hS : Pkg17Styling05.SibsIn P t) {rc : RCtx} {l₁ l₂ : List Rel} {r : Rel} {x e : TRef}
    (h : At P env rc l₁ r x l₂ e) : e ∈ elements t → x ∈ elements t ∧ Might P env rc r x .bwd := by
  induction h with
  | here h1 _ => exact fun he => ⟨he, h1⟩
  | @step l₂ q e p _ h2 _ ih =>
    intro he
    refine ih ((mem_elements p).mpr ?_)
    have he := (mem_elements e).mp he
    unfold Reach at h2
    split at h2
    · exact ancestors_in _ e.ctx e.node he.1 p h2
    · exact ancestors_in _ e.ctx e.node he.1 p h2
    · obtain ⟨b, h2⟩ := h2; exact hS _ _ e.node e.ctx he.1 p b h2
    · obtain ⟨b, h2⟩ := h2; exact hS _ _ e.node e.ctx he.1 p b h2
    · exact h2.elim

/-- Forwards too (sec-applycombinator), each scoped relative selector is compared with an element of the
    component. -/
theorem forward_mem {P : AParams} {env : Env} (hS : Pkg17Styling05.SibsIn P t) {rc : RCtx} {r : Rel} (hg : r.isGlobal = false) :
    ∀ (l : List Rel), Linked l → r ∈ l → ∀ e ∈ elements t, Applies P env rc l e .fwd →
      ∃ x ∈ elements t, Might P env rc r x .fwd := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons q l ih =>
    intro hl hr e he h
    obtain ⟨h1, h2⟩ := (applies_fwd rc l q e).mp h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨e, he, h1⟩
    · cases l with
      | nil => simp at hr
      | cons q' l =>
        have ih := ih ⟨fun x hx => hl.1 x (List.mem_cons_of_mem _ hx), fun x hx => hl.2 x (List.mem_cons_of_mem _ hx)⟩ hr
        have h2 := h2 q' l rfl
        have he' := (mem_elements e).mp he
        have hq := hl.2 q' (by simp)
        have hq' := hl.1 q' (by simp)
        unfold After at h2
        split at h2
        · rename_i hc; exact absurd hc hq
        · rename_i hc; exact absurd hc hq'
        · obtain ⟨p, hp, h⟩ := h2
          exact ih p ((mem_elements p).mpr (descendants_in he' _ p hp)) h
        · obtain ⟨p, hp, h⟩ := h2
          exact ih p ((mem_elements p).mpr (descendants_in he' _ p hp)) h
        · rcases h2 with ⟨p, b, hp, h⟩ | ⟨y, b, hy, hy', _⟩
          · exact ih p ((mem_elements p).mpr (hS _ _ e.node e.ctx he'.1 p b hp)) h
          · rw [hy, List.mem_singleton] at hr
            rw [← hr, hg] at hy'; simp at hy'

/-- A relative selector with a class selector is not global for the matching, if it is scoped (`keeps`) and
    has no bare `:global` (sec-everyisglobal). -/
theorem class_not_glob {env : Env} {rc : RCtx} {r : Rel} {n : String} (hk : keeps env r = true)
    (hn : .cls n ∈ r.sels) : ¬ Glob env rc r := by
  simp only [keeps, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  unfold Glob
  rw [Nat.add_comm, globalFM_succ, hk.2, hk.1.1]
  simp only [Bool.or_self, Bool.false_or, Bool.and_eq_true, List.all_eq_true, not_and]
  intro h
  exact absurd (h _ hn) (by simp [globS, unscopedS])

/-- **class.css, second half: a `class:` directive does not make a class selector with another name used.** Let `c` be
    a complex selector of a rule at any depth with the scoped relative selector `r`, which contains `.n`. If `.n`
    might match no element of the component when its `class:` directives with other names are left out
    (`withoutOther`), then `c` is reported, whatever these directives are. `isNestedInGlobalParent` is the
    exception of css.analysis.nesting-global-parent, `Linked` leaves out the combinator `||`, which the analysis
    does not compare, and a relative selector with `:root` is matched outside the component. -/
theorem other_reported (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {block : List Item}
    (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel) (hl : Linked c.rels) {r : Rel} (hr : r ∈ c.rels)
    (hk : keeps (envOf sheet false) r = true) (hroot : r.sels.any (Simple.isPC "root") = false) (hb : noBlock r.sels)
    (hp : isNestedInGlobalParent c (sel :: rc) = false) {n : String} (hn : .cls n ∈ r.sels)
    (hm : ∀ x ∈ elements t, amm lits "class" (some n) (some .incl) false (withoutOther n x.node.attrs) = false) :
    c.id ∈ warnings (AParams.fixZWith lits) sheet t := by
  have hS := sibsIn_fixZ lits t
  have hng := class_not_glob (rc := sel :: rc) hk hn
  refine scoped_part_reported hS hd hat hc hr hng (by rwa [rootHas_plain hroot]) hp ?_
  have hno : ∀ k, ∀ x ∈ elements t, ∀ dir,
      ¬ Might (AParams.fixZWith lits) (envOf sheet false) (sel :: rc) ⟨r.id, k, r.sels⟩ x dir := by
    intro k x hx dir h
    have h1 := might_all _ _ _ _ _ _ hb h _ hn
    have h2 : amm lits "class" (some n) (some .incl) false x.node.attrs = true := h1
    rw [class_other, hm x hx] at h2
    simp at h2
  obtain ⟨l₁, k, l₂, hsp⟩ := scoped_place (envOf sheet false) (sel :: rc) c hr hk hroot
  have hlm := linked_matching (envOf sheet false) (sel :: rc) hl
  intro e he dir h
  rw [hsp] at hlm h
  cases dir with
  | bwd =>
    obtain ⟨x, hx⟩ := applies_at (fun h => hng (glob_comb h)) _ rfl hlm.after h
    obtain ⟨h1, h2⟩ := hx.mem hS he
    exact hno k x h1 .bwd h2
  | fwd =>
    have hg : (⟨r.id, k, r.sels⟩ : Rel).isGlobal = false := by
      have := hk
      simp only [keeps, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
      exact this.2
    obtain ⟨x, h1, h2⟩ := forward_mem hS hg _ hlm (by simp) e he h
    exact hno k x h1 .fwd h2

/-- `other_reported` for a component whose elements have no spread attribute, no `class:n` directive, and only
    `class` attributes with known possible values, none of which has the class `n` (class.css): `.n` is reported,
    however many other `class:` directives the elements have. -/
theorem only_others_reported (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {block : List Item}
    (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel) (hl : Linked c.rels) {r : Rel} (hr : r ∈ c.rels)
    (hk : keeps (envOf sheet false) r = true) (hroot : r.sels.any (Simple.isPC "root") = false) (hb : noBlock r.sels)
    (hp : isNestedInGlobalParent c (sel :: rc) = false) {n : String} (hn : .cls n ∈ r.sels)
    (hbind : ∀ x ∈ elements t, Pkg17Styling04.NoBind "class" x.node.attrs)
    (h1 : ∀ x ∈ elements t, ∀ rt, .spread rt ∉ x.node.attrs) (h2 : ∀ x ∈ elements t, ∀ on, .classDir n on ∉ x.node.attrs)
    (h3 : ∀ x ∈ elements t, ∀ a v, .attr a v ∈ x.node.attrs → ciEq a "class" = true →
      ¬ Pkg17Styling04.Unknown lits true v ∧ ∀ w, Pkg17Styling04.Value lits true v w → ¬ Pkg17Styling04.Word n w) :
    c.id ∈ warnings (AParams.fixZWith lits) sheet t := by
  refine other_reported hd hat hc hl hr hk hroot hb hp hn ?_
  intro x hx
  rw [← class_other, Bool.eq_false_iff]
  intro h
  rcases (Pkg17Styling04.class_iff lits _ n (hbind x hx)).mp h with ⟨rt, h⟩ | ⟨on, h⟩ | ⟨a, v, h, ha, hv⟩
  · exact h1 x hx rt h
  · exact h2 x hx on h
  · rcases hv with hv | ⟨w, hv, hw⟩
    · exact (h3 x hx a v h ha).1 hv
    · exact (h3 x hx a v h ha).2 w hv hw

/-! ### Class selectors with another name in arguments and parent rules -/

theorem truncate_one (env : Env) {c : Cx} {r : Rel} (h : c.rels = [r]) (hk : keeps env r = true)
    (hroot : r.sels.any (Simple.isPC "root") = false) : truncate env c = [r] := by
  obtain ⟨j, rels⟩ := c
  obtain rfl : rels = [r] := h
  have h0 : truncate env ⟨0, []⟩ = [] := rfl
  rw [truncate_step env 0 j r [], h0]
  simp [hk, rootHas_plain hroot]

theorem might_eta {P : AParams} {env : Env} {rc : RCtx} {r : Rel} {x : TRef} {dir : Dir} (h : Might P env rc r x dir) :
    Might P env rc ⟨r.id, r.comb, r.sels⟩ x dir := by cases r; exact h

/-- What every match compares with a relative selector that is not global for the matching: some element of the
    component (sec-applyselector), in both directions. -/
theorem compared {P : AParams} {env : Env} (hS : Pkg17Styling05.SibsIn P t) {rc : RCtx} {l : List Rel} {r : Rel} (hl : Linked l)
    (hr : r ∈ l) (hng : ¬ Glob env rc r) {e : TRef} (he : e ∈ elements t) {dir : Dir} (h : Applies P env rc l e dir) :
    ∃ x ∈ elements t, Might P env rc r x dir := by
  cases dir with
  | bwd =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hr
    obtain ⟨x, hx⟩ := applies_at hng _ rfl hl.after h
    obtain ⟨h1, h2⟩ := hx.mem hS he
    exact ⟨x, h1, h2⟩
  | fwd =>
    have hg : r.isGlobal = false := by
      cases h : r.isGlobal with
      | false => rfl
      | true => exact absurd (glob_of_globalish (Or.inl h)) hng
    exact forward_mem hS hg _ hl hr e he h

variable (lits t) in
/-- The simple selector allows no element of the component, because of class selectors with a name that no element
    might have (class.css), directly or in arguments and parent rules at any depth. `cls`: `.n` might match no
    element when the `class:` directives with other names are left out. `basic`: another selector that matches no
    element. `isWhere`, `has`, `nest`: every argument, or every selector of the parent rule, has a scoped relative
    selector (`f c`) with such a simple selector (`g c`). An argument of `:is(...)` with several relative selectors
    counts as a match (css.analysis.is-where), so it is left out. -/
inductive Never (env : Env) : RCtx → Simple → Prop
  | cls {rc n} : (∀ x ∈ elements t, amm lits "class" (some n) (some .incl) false (withoutOther n x.node.attrs) = false) →
      Never env rc (.cls n)
  | basic {rc s} : s ≠ .nest → (∀ y a, s ≠ .pc y a) → (∀ x ∈ elements t, basicOk (AParams.fixZWith lits) x s = false) →
      Never env rc s
  | isWhere {rc y a} (f : Cx → Rel) (g : Cx → Simple) : y = "is" ∨ y = "where" →
      (∀ c ∈ a, c.rels = [f c] ∧ keeps env (f c) = true ∧ (f c).sels.any (Simple.isPC "root") = false ∧
        noBlock (f c).sels ∧ g c ∈ (f c).sels) →
      (∀ c ∈ a, Never env rc (g c)) → Never env rc (.pc y (some a))
  | has {rc a} (f : Cx → Rel) (g : Cx → Simple) : a ≠ [] →
      (∀ c ∈ a, Linked c.rels ∧ f c ∈ c.rels ∧ keeps env (f c) = true ∧ (f c).sels.any (Simple.isPC "root") = false ∧
        noBlock (f c).sels ∧ g c ∈ (f c).sels) →
      (∀ c ∈ a, Never env rc (g c)) → Never env rc (.pc "has" (some a))
  | nest {q parent prc} (f : Cx → Rel) (g : Cx → Simple) :
      (∀ c ∈ parent, Linked c.rels ∧ f c ∈ c.rels ∧ keeps env (f c) = true ∧ (f c).sels.any (Simple.isPC "root") = false ∧
        noBlock (f c).sels ∧ g c ∈ (f c).sels) →
      (∀ c ∈ parent, Never env (parent :: prc) (g c)) → Never env (q :: parent :: prc) .nest

theorem keeps_not {env : Env} {r : Rel} (h : keeps env r = true) : r.isGlobal = false ∧ env.globalLike r = false := by
  simp only [keeps, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨h.2, h.1.1⟩

/-- A scoped relative selector with a simple selector that is neither global nor an unscoped pseudo-class is not
    global for the matching (sec-everyisglobal). -/
theorem not_glob_of {env : Env} {rc : RCtx} {r : Rel} {s : Simple} (h1 : r.isGlobal = false) (h2 : env.globalLike r = false)
    (hs : s ∈ r.sels) (h : ∀ n, cS (gCost rc.tail) 0 s ≤ n → globS env n rc s = false ∧ unscopedS s = false) :
    ¬ Glob env rc r := by
  have hc := cT_mem (gCost rc.tail) 0 hs
  obtain ⟨h3, h4⟩ := h (cT (gCost rc.tail) 0 r.sels) (by omega)
  unfold Glob
  rw [Nat.add_comm, globalFM_succ, h1, h2]
  simp only [Bool.or_self, Bool.false_or, Bool.and_eq_true, List.all_eq_true, not_and]
  intro h
  exact absurd (h _ hs) (by simp [h3, h4])

theorem Never.scoped {env : Env} {rc : RCtx} {s : Simple} (h : Never lits t env rc s) :
    ∀ n, cS (gCost rc.tail) 0 s ≤ n → globS env n rc s = false ∧ unscopedS s = false := by
  -- a complex selector with a relative selector that is not global for the matching is not global
  have rels : ∀ {rc : RCtx} {a : List Cx} {n : Nat} {c : Cx} {r : Rel}, c ∈ a → r ∈ c.rels → cL (gCost rc.tail) 0 a ≤ n →
      ¬ Glob env rc r → (c.rels.all fun q => isGlobalFM env n q rc) = false := by
    intro rc a n c r hc hr hn hg
    have h1 := cL_mem (gCost rc.tail) 0 hc
    have h2 := cR_mem (gCost rc.tail) 0 hr
    rw [Bool.eq_false_iff]
    intro h
    exact hg ((glob_fuel (by omega)).mp (List.all_eq_true.mp h r hr))
  induction h with
  | cls _ => intro n _; exact ⟨rfl, rfl⟩
  | @basic rc s h1 h2 _ =>
    intro n _
    cases s with
    | nest => exact absurd rfl h1
    | pc y a => exact absurd rfl (h2 y a)
    | _ => exact ⟨rfl, rfl⟩
  | @isWhere rc y a f g hy hf _ ih =>
    intro n hn
    have hy' : (y == "is" || y == "where") = true := by simpa using hy
    refine ⟨?_, by simp [unscopedS, hy']⟩
    simp only [globS, hy', Bool.true_and, List.any_eq_false, Bool.not_eq_true]
    intro c hc
    obtain ⟨h1, h2, _, _, h5⟩ := hf c hc
    exact rels hc (r := f c) (by rw [h1]; simp) (by simp only [cS] at hn; omega)
      (not_glob_of (keeps_not h2).1 (keeps_not h2).2 h5 (ih c hc))
  | @has rc a f g hne hf _ ih =>
    intro n hn
    refine ⟨by simp [globS], ?_⟩
    have key : cxsAllGlobal a = false := by
      cases a with
      | nil => exact absurd rfl hne
      | cons c cs =>
        obtain ⟨_, h1, h2, _⟩ := hf c (by simp)
        obtain ⟨j, rs⟩ := c
        have hr : ∀ l : List Rel, f ⟨j, rs⟩ ∈ l → relsAllGlobal l = false := by
          intro l
          induction l with
          | nil => intro h; simp at h
          | cons x l ihl =>
            intro h
            rw [show relsAllGlobal (x :: l) = (x.isGlobal && relsAllGlobal l) by obtain ⟨_, _, _⟩ := x; rw [relsAllGlobal]; rfl]
            rcases List.mem_cons.mp h with h | h
            · rw [← h, (keeps_not h2).1]; rfl
            · rw [ihl h, Bool.and_false]
        rw [cxsAllGlobal, hr rs h1]; rfl
    simp [unscopedS, Simple.unscopedPC, key]
  | @nest q parent prc f g hf _ ih =>
    intro n hn
    refine ⟨?_, rfl⟩
    simp only [globS, List.tail_cons, List.any_eq_false, Bool.not_eq_true]
    intro c hc
    obtain ⟨_, h1, h2, _, _, h5⟩ := hf c hc
    refine rels (rc := parent :: prc) hc h1 ?_ (not_glob_of (keeps_not h2).1 (keeps_not h2).2 h5 (ih c hc))
    simp only [cS, List.tail_cons, gCost] at hn ⊢; omega

theorem Never.not_glob {env : Env} {rc : RCtx} {s : Simple} (h : Never lits t env rc s) {r : Rel} (hk : keeps env r = true)
    (hs : s ∈ r.sels) : ¬ Glob env rc r :=
  not_glob_of (keeps_not hk).1 (keeps_not hk).2 hs h.scoped

/-- **`class:` directives of other names do not help at any depth** (class.css): RelativeSelectorMightApply
    (sec-relativeselectormightapply) accepts no element of the component for a simple selector as in `Never`, in either
    direction. -/
theorem Never.no {env : Env} {rc : RCtx} {s : Simple} (h : Never lits t env rc s) :
    ∀ x ∈ elements t, ∀ dir, ¬ SimpleOk (AParams.fixZWith lits) env rc x dir s := by
  have hS := sibsIn_fixZ lits t
  have rel : ∀ {rc : RCtx} {r : Rel} {s : Simple}, noBlock r.sels → s ∈ r.sels →
      (∀ x ∈ elements t, ∀ dir, ¬ SimpleOk (AParams.fixZWith lits) env rc x dir s) →
      ∀ k, ∀ x ∈ elements t, ∀ dir, ¬ Might (AParams.fixZWith lits) env rc ⟨r.id, k, r.sels⟩ x dir :=
    fun hb hs h k x hx dir hm => h x hx dir (might_all _ _ _ _ _ _ hb hm _ hs)
  induction h with
  | @cls rc n h =>
    intro x hx dir h1
    have h2 : amm lits "class" (some n) (some .incl) false x.node.attrs = true := h1
    rw [class_other, h x hx] at h2
    simp at h2
  | @basic rc s h1 h2 h =>
    intro x hx dir h3
    have : basicOk (AParams.fixZWith lits) x s = true := by
      cases s with
      | nest => exact absurd rfl h1
      | pc y a => exact absurd rfl (h2 y a)
      | _ => exact h3
    rw [h x hx] at this; simp at this
  | @isWhere rc y a f g hy hf _ ih =>
    intro x hx dir h
    have h : ∃ c ∈ a, IsOk (AParams.fixZWith lits) env rc x c := by
      rcases hy with rfl | rfl <;> simpa [SimpleOk] using h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf c hc
    have ht := truncate_one env h1 h2 h3
    unfold IsOk at h
    rw [ht, h1] at h
    rcases h with h | h | h
    · simp at h
    · exact rel h4 h5 (ih c hc) (f c).comb x hx .bwd (might_eta ((applies_bwd rc [] (f c) x).mp h).1)
    · simp at h
  | @has rc a f g hne hf hg ih =>
    intro x hx dir h
    have h : ∃ c ∈ a, HasOk (AParams.fixZWith lits) env rc x c := by simpa [SimpleOk] using h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf c hc
    have hl := linked_truncate env h0
    have hmem : f c ∈ truncate env c := by
      have := truncate_keeps env c.id h2 c.rels h1
      rwa [rootHas_plain h3] at this
    have none_ : ∀ p ∈ elements t, ¬ Applies (AParams.fixZWith lits) env rc (truncate env c) p .fwd := by
      intro p hp h
      obtain ⟨y, hy, hm⟩ := compared hS hl hmem ((hg c hc).not_glob h2 h5) hp h
      exact rel h4 h5 (ih c hc) (f c).comb y hy .fwd (might_eta hm)
    unfold HasOk at h
    split at h
    · rename_i ht; rw [ht] at hmem; simp at hmem
    · rename_i first rest ht
      rw [ht] at hl hmem none_
      have hx' := (mem_elements x).mp hx
      rcases h with ⟨_, h⟩ | h
      · exact none_ x hx h
      · unfold After at h
        split at h
        · rename_i hk; simp at hk
        · rename_i hk
          have := hl.1 first (by simp)
          cases hf : first.comb <;> simp_all
        · obtain ⟨p, hp, h⟩ := h
          exact none_ p ((mem_elements p).mpr (descendants_in hx' _ p hp)) h
        · obtain ⟨p, hp, h⟩ := h
          exact none_ p ((mem_elements p).mpr (descendants_in hx' _ p hp)) h
        · rcases h with ⟨p, b, hp, h⟩ | ⟨y, b, hy, hy', _⟩
          · exact none_ p ((mem_elements p).mpr (hS _ _ x.node x.ctx hx'.1 p b hp)) h
          · rw [hy, List.mem_singleton] at hmem
            rw [← hmem, (keeps_not h2).1] at hy'; simp at hy'
  | @nest q parent prc f g hf hg ih =>
    intro x hx dir h
    obtain ⟨c, hc, h⟩ : ∃ c ∈ parent, ParentOk (AParams.fixZWith lits) env (parent :: prc) x dir c := h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf c hc
    have hng := (hg c hc).not_glob h2 h5
    rcases h with h | h
    · obtain ⟨l₁, k, l₂, hsp⟩ := scoped_place env (parent :: prc) c h1 h2 h3
      obtain ⟨y, hy, hm⟩ := compared hS (linked_matching env (parent :: prc) h0) (r := ⟨(f c).id, k, (f c).sels⟩)
        (by rw [hsp]; simp) (fun h => hng (glob_comb h)) hx h
      exact rel h4 h5 (ih c hc) k y hy dir hm
    · exact hng (h _ h1)

/-- **class.css, second half, at any depth.** A complex selector `c` of a rule at any depth is reported if one of its
    scoped relative selectors has a simple selector that no element allows because of class selectors with another name
    (`Never`): `.n` itself, or `:is(.n)`, `:has(> .n)`, `&` under a parent rule `.n`, and so on. The exceptions are
    those of `other_reported`. -/
theorem never_reported (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {block : List Item}
    (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel) (hl : Linked c.rels) {r : Rel} (hr : r ∈ c.rels)
    (hk : keeps (envOf sheet false) r = true) (hroot : r.sels.any (Simple.isPC "root") = false) (hb : noBlock r.sels)
    (hp : isNestedInGlobalParent c (sel :: rc) = false) {s : Simple} (hs : s ∈ r.sels)
    (hm : Never lits t (envOf sheet false) (sel :: rc) s) : c.id ∈ warnings (AParams.fixZWith lits) sheet t := by
  have hS := sibsIn_fixZ lits t
  have hng := hm.not_glob hk hs
  refine scoped_part_reported hS hd hat hc hr hng (by rwa [rootHas_plain hroot]) hp ?_
  obtain ⟨l₁, k, l₂, hsp⟩ := scoped_place (envOf sheet false) (sel :: rc) c hr hk hroot
  intro e he dir h
  obtain ⟨x, hx, h1⟩ := compared hS (linked_matching (envOf sheet false) (sel :: rc) hl) (r := ⟨r.id, k, r.sels⟩)
    (by rw [hsp]; simp) (fun h => hng (glob_comb h)) he h
  exact hm.no x hx dir (might_all _ _ _ _ _ _ hb h1 _ hs)

/-- `never_reported` for the `&` that MatchingSelectors writes before a nested selector without one
    (sec-matchingselectors): in `.n { b { } }`, `b` is reported if no selector of the parent rule might match, although
    the elements have `class:` directives with other names. `r` is any scoped part of `c`
    (`scoped_part_reported`); `h0`: the number 0 of the `&` that is written is not that of a relative selector after a
    bare `:global`, which is never at the position 0. -/
theorem never_nested_reported (hd : Distinct sheet) {q parent : List Cx} {prc : RCtx} {block : List Item}
    (hat : RuleAt [] sheet (parent :: prc) q block) {c : Cx} (hc : c ∈ q) (hl : Linked c.rels)
    (hn : relsHasNest (truncate (envOf sheet false) c) = false) {r : Rel} (hr : r ∈ c.rels)
    (hs : ¬ Glob (envOf sheet false) (q :: parent :: prc) r)
    (hroot : ¬ Glob (envOf sheet false) (q :: parent :: prc) (rootHas (envOf sheet false) r))
    (hp : isNestedInGlobalParent c (q :: parent :: prc) = false)
    (h0 : (envOf sheet false).globalLike nestRel = false) (hm : Never lits t (envOf sheet false) (q :: parent :: prc) .nest) :
    c.id ∈ warnings (AParams.fixZWith lits) sheet t := by
  have hS := sibsIn_fixZ lits t
  refine scoped_part_reported hS hd hat hc hr hs hroot hp ?_
  intro e he dir h
  have hmem : nestRel ∈ matchingSelectors (envOf sheet false) (q :: parent :: prc) c := by
    unfold matchingSelectors at h ⊢
    simp only [hn] at h ⊢
    cases ht : truncate (envOf sheet false) c with
    | nil => rw [ht] at h; exact absurd h (by simpa using applies_nil _ e dir)
    | cons x xs => simp
  obtain ⟨x, hx, h1⟩ := compared hS (linked_matching (envOf sheet false) (q :: parent :: prc) hl) hmem
    (not_glob_of rfl h0 (by simp [nestRel]) hm.scoped) he h
  exact hm.no x hx dir (might_all _ _ _ _ _ _ (by simp [noBlock, Simple.isBareGlobal]) h1 _ (List.mem_singleton.mpr rfl))

/-- **class.css, second half, for the arguments of `:is(...)` and `:where(...)`**: an argument `o` in a used complex
    selector `q` (css.unused.in-is), at any depth, is reported if it is one scoped relative selector with a simple
    selector as in `Never`, such as `.n`. An argument with several relative selectors counts as a match
    (css.analysis.is-where). -/
theorem never_argument_reported (hd : Distinct sheet) {q o : Occ} (hv : Visits sheet (some q) o)
    (hq : q.c.id ∈ (pruneU (AParams.fixZWith lits) sheet t).used) (hx : o.exempt = false) {r : Rel} (hr : o.c.rels = [r])
    (hk : keeps (envOf sheet false) r = true) (hroot : r.sels.any (Simple.isPC "root") = false) (hb : noBlock r.sels)
    {s : Simple} (hs : s ∈ r.sels) (hm : Never lits t (envOf sheet false) o.rc s) :
    o.c.id ∈ warnings (AParams.fixZWith lits) sheet t := by
  refine in_is (sibsIn_fixZ lits t) hd hv hq ?_ ?_
  · rintro (h | h)
    · rw [hx] at h; simp at h
    · have := h r (by rw [hr]; simp)
      rw [(keeps_not hk).1, (keeps_not hk).2] at this
      simp at this
  · intro e he h
    unfold IsOk at h
    rw [truncate_one _ hr hk hroot, hr] at h
    rcases h with h | h | h
    · simp at h
    · exact hm.no e he .bwd (might_all _ _ _ _ _ _ hb (might_eta ((applies_bwd o.rc [] r e).mp h).1) _ hs)
    · simp at h

end

end SvelteStyle.Pkg14ElementDirectives11
