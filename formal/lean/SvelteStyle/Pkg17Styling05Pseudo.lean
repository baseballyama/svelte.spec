/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: what each simple selector asks of an element
  (sec-relativeselectormightapply): `:has(...)` (css.analysis.has), `:is(...)` and `:where(...)`
  (css.analysis.is-where), `:not(...)` (css.analysis.not) and the nesting selector (css.analysis.nesting),
  in any place of any compound selector, for every element.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Match

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

section
variable (P : AParams) (env : Env)

/-- An argument `c` of `:is(...)` or `:where(...)` makes the pseudo-class match `e` (css.analysis.is-where):
    `c` is global (Truncate leaves nothing), or might match `e`, or has several relative selectors. -/
def IsOk (rc : RCtx) (e : TRef) (c : Cx) : Prop :=
  truncate env c = [] ∨ Applies P env rc (truncate env c) e .bwd ∨ 1 < c.rels.length

/-- A selector of a rule with the context `rc` is in a global context (css.analysis.has, step 1.a.i of
    sec-relativeselectormightapply): the rule or one of its ancestor rules has a relative selector that is
    global for the matching, or the outermost of them has a `:root` or a `:global(...)`. -/
def InGlobalContext (rc : RCtx) : Prop :=
  (∃ i q, rc[i]? = some q ∧ ∃ c ∈ q, ∃ p ∈ c.rels, Glob env (rc.drop i) p) ∨
  ∃ q, rc.getLast? = some q ∧ ∃ c ∈ q, ∃ r ∈ c.rels, ∃ s ∈ r.sels,
    (∃ a, s = .pc "root" a) ∨ ∃ a, s = .pc "global" (some a)

/-- An argument `c` of `:has(...)` makes the pseudo-class match `e` (css.analysis.has): `c` is global; or, in
    a global context, `c` might match from `e` itself; or it might match from a descendant of `e`, or, if it
    begins with a combinator, from a child or a following sibling of `e` (`After`). -/
def HasOk (rc : RCtx) (e : TRef) (c : Cx) : Prop :=
  match truncate env c with
  | [] => True
  | first :: rest => (InGlobalContext env rc ∧ Applies P env rc (first :: rest) e .fwd) ∨
      After P env rc (some (first.comb.getD .desc)) (first :: rest) e

/-- A complex selector `c` of the parent rule, whose rule context is `rc`, makes `&` match `e`
    (css.analysis.nesting): `c`, with the selectors of its own parent rule, might match `e`, or `c` is
    global for the matching. -/
def ParentOk (rc : RCtx) (e : TRef) (dir : Dir) (c : Cx) : Prop :=
  Applies P env rc (matchingSelectors env rc c) e dir ∨ ∀ q ∈ c.rels, Glob env rc q

/-- What a simple selector asks of the element `e` (step 1 of sec-relativeselectormightapply), except a
    `:global(...)` that is a whole relative selector and what follows a bare `:global`. -/
def SimpleOk (rc : RCtx) (e : TRef) (dir : Dir) : Simple → Prop
  | .nest => match rc with
    | _ :: parent :: prc => ∃ c ∈ parent, ParentOk P env (parent :: prc) e dir c
    | _ => True
  | .pc n (some a) =>
    if n = "has" then ∃ c ∈ a, HasOk P env rc e c
    else if n = "global" ∨ n = "not" then True
    else if n = "is" ∨ n = "where" then ∃ c ∈ a, IsOk P env rc e c
    else basicOk P e (.pc n (some a)) = true
  | .pc n none => n = "global" ∨ basicOk P e (.pc n none) = true
  | s => basicOk P e s = true

variable {P env}

theorem includeSelf_iff {n : Nat} {rc : RCtx} (hn : gCost rc ≤ n) :
    includeSelf env n rc = true ↔ InGlobalContext env rc := by
  unfold includeSelf InGlobalContext
  rw [Bool.or_eq_true]
  apply or_congr
  · simp only [List.any_eq_true, Prod.exists]
    have key : ∀ q i, rc[i]? = some q → ∀ c ∈ q, ∀ p ∈ c.rels,
        (isGlobalFM env n p (rc.drop i) = true ↔ Glob env (rc.drop i) p) := by
      intro q i hget c hc p hp
      have hdrop : rc.drop i = q :: rc.drop (i + 1) := by
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hget
        rw [List.drop_eq_getElem_cons hlt, he]
      have h1 := gCost_drop rc i
      have h2 := cL_mem (gCost (rc.drop (i + 1))) 0 hc
      have h3 := cR_mem (gCost (rc.drop (i + 1))) 0 hp
      rw [hdrop] at h1 ⊢
      rw [gCost] at h1
      exact glob_fuel (by simp only [List.tail_cons]; omega)
    constructor
    · rintro ⟨q, i, hqi, c, hc, p, hp, h⟩
      have hget := List.mem_zipIdx_iff_getElem?.mp hqi
      exact ⟨i, q, hget, c, hc, p, hp, (key q i hget c hc p hp).mp h⟩
    · rintro ⟨i, q, hget, c, hc, p, hp, h⟩
      exact ⟨q, i, List.mem_zipIdx_iff_getElem?.mpr hget, c, hc, p, hp, (key q i hget c hc p hp).mpr h⟩
  · cases rc.getLast? with
    | none => simp
    | some q =>
      simp only [Option.map_some, Option.getD_some, List.any_eq_true, Option.some.injEq, exists_eq_left']
      refine exists_congr fun c => and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
        exists_congr fun s => and_congr_right fun _ => ?_
      constructor
      · intro h
        split at h
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
        · simp at h
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> rfl

/-- RelativeSelectorMightApply does not look at the combinator (sec-relativeselectormightapply). -/
theorem simples_comb (n : Nat) (r : Rel) (k : Option Comb) (rc : RCtx) (e : TRef) (dir : Dir) :
    ∀ ss, simplesApplyP P env n { r with comb := k } rc e dir ss = simplesApplyP P env n r rc e dir ss := by
  induction n with
  | zero => intro ss; cases ss <;> rfl
  | succ n ih =>
    intro ss
    cases ss with
    | nil => rw [simples_nil, simples_nil]
    | cons s ss =>
      rw [simplesApplyP.eq_def, simplesApplyP.eq_def]
      simp only [ih]

theorem might_comb (rc : RCtx) (r : Rel) (k : Option Comb) (e : TRef) (dir : Dir) :
    Might P env rc { r with comb := k } e dir ↔ Might P env rc r e dir := by
  unfold Might
  simp only [Nat.add_comm 1, mightApplyP]
  rw [simples_comb]

/-- Forwards, the combinator of the first relative selector plays no part (sec-applycombinator). -/
theorem fwd_comb (rc : RCtx) (r : Rel) (k : Option Comb) (l : List Rel) (e : TRef) :
    Applies P env rc ({ r with comb := k } :: l) e .fwd ↔ Applies P env rc (r :: l) e .fwd := by
  rw [applies_fwd, applies_fwd, might_comb]

theorem star_might (rc : RCtx) (e : TRef) (dir : Dir) : Might P env rc univRel e dir := by
  unfold Might
  have h : 1 + cmpCost rc univRel.sels = (15 : Nat) + 1 := rfl
  rw [h, mightApplyP]
  have : univRel.sels = [.type "*" none] := rfl
  rw [this, simples_basic _ _ _ _ _ _ _ _ _ rfl]
  simp [basicOk, simples_nil]

/-- An argument of `:has(...)`, applied below or after an element (css.analysis.has). -/
theorem below_iff (rc : RCtx) (first : Rel) (rest : List Rel) (e : TRef) :
    Applies P env rc (belowRels (first :: rest)) e .fwd ↔
      After P env rc (some (first.comb.getD .desc)) (first :: rest) e := by
  unfold belowRels
  rw [applies_fwd]
  have hk : (first.comb.orElse fun _ => some .desc) = some (first.comb.getD .desc) := by
    cases first.comb <;> rfl
  have ha : After P env rc (some (first.comb.getD .desc)) ({ first with comb := some (first.comb.getD .desc) } :: rest) e ↔
      After P env rc (some (first.comb.getD .desc)) (first :: rest) e := by
    generalize first.comb.getD .desc = k
    unfold After
    cases k <;> simp only [fwd_comb]
    all_goals
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨q, b, h1, h2, h3⟩
        simp only [List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨first, b, rfl, h2, h3⟩
      · rintro ⟨q, b, h1, h2, h3⟩
        simp only [List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨_, b, rfl, h2, h3⟩
  rw [hk, ← ha]
  constructor
  · rintro ⟨_, h⟩; exact h _ _ rfl
  · intro h
    refine ⟨star_might rc e .fwd, ?_⟩
    rintro q l' heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact h

theorem hasArg_iff {n : Nat} {rc : RCtx} {c : Cx} (h : gCost rc + cR (rCost rc.tail) (gCost rc) (truncate env c) + 19 ≤ n)
    (e : TRef) : (hasArg P env n rc e c).1 = true ↔ HasOk P env rc e c := by
  unfold hasArg HasOk
  cases ht : truncate env c with
  | nil => simp
  | cons first rest =>
    rw [ht] at h
    have hs := includeSelf_iff (env := env) (n := n) (rc := rc) (by omega)
    have h1 : selCost rc (selfRels (first :: rest)) ≤ n := by rw [selfRels, selCost, cR_comb]; omega
    have h2 : selCost rc (belowRels (first :: rest)) ≤ n := by
      have h' : cR (rCost rc.tail) (gCost rc) (belowRels (first :: rest)) = 4 + (14 + 0 + 0) +
        cR (rCost rc.tail) (gCost rc) ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := rfl
      rw [selCost, h', cR_comb]; omega
    simp only [apply_fuel h1, apply_fuel h2, Bool.or_eq_true]
    rw [← below_iff, ← fwd_comb rc first none rest e, ← hs]
    unfold Applies
    cases includeSelf env n rc <;> simp [selfRels]

theorem argRes_iff {n : Nat} {rc : RCtx} {c : Cx} (h : selCost rc (truncate env c) ≤ n) (e : TRef) :
    (argRes P env n rc e c).1 = true ↔ IsOk P env rc e c := by
  unfold argRes IsOk Applies
  simp only [apply_fuel h]
  by_cases h1 : truncate env c = []
  · simp [h1]
  · have : (truncate env c).isEmpty = false := by simpa using h1
    simp only [this, Bool.false_eq_true, ↓reduceIte, h1, false_or]
    by_cases h2 : (applyC P env rc (truncate env c) e .bwd).1 = true
    · simp [h2]
    · by_cases h3 : c.rels.length > 1
      · simp [h2, h3]
      · simp [h2, h3]

theorem nestArg_iff {n : Nat} {rc : RCtx} {c : Cx} (h : 19 + rCost rc.tail + cR (rCost rc.tail) (gCost rc) c.rels ≤ n)
    (e : TRef) (dir : Dir) : (nestArg P env n rc e dir c).1 = true ↔ ParentOk P env rc e dir c := by
  have h1 := cR_matching (rCost rc.tail) (gCost rc) env rc c
  unfold nestArg ParentOk Applies
  simp only [apply_fuel (P := P) (l := matchingSelectors env rc c) (rc := rc) (n := n) (by rw [selCost]; omega), Bool.or_eq_true]
  rw [glob_all (by omega)]

theorem someOf_iff {α : Type} (l : List α) (f : α → Bool × Marks) (Q : α → Prop) (hf : ∀ x ∈ l, ((f x).1 = true ↔ Q x))
    (next : Bool × Marks) : (someOf (l.map f) next).1 = true ↔ (∃ x ∈ l, Q x) ∧ next.1 = true := by
  have h : (l.map f).any (·.1) = true ↔ ∃ x ∈ l, Q x := by
    simp only [List.any_map, List.any_eq_true, Function.comp]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hf x hx).mp h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, (hf x hx).mpr h⟩⟩
  unfold someOf
  split
  · rename_i h'; simp [h.mp h']
  · rename_i h'
    exact ⟨fun h => absurd h (by simp), fun h1 => absurd (h.mpr h1.1) h'⟩

/-- **RelativeSelectorMightApply, step by step** (sec-relativeselectormightapply): the simple selectors `ss`
    of a relative selector allow a match exactly when each of them, up to a bare `:global`, does. The
    hypothesis leaves out a `:global(...)` that is the whole relative selector (`might_global`). -/
theorem simples_iff (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) : ∀ (ss : List Simple),
    (r.sels.length = 1 → ∀ a, .pc "global" (some a) ∉ ss) → ∀ n, cmpCost rc ss ≤ n →
    ((simplesApplyP P env n r rc e dir ss).1 = true ↔
      ∀ s ∈ ss.takeWhile (fun s => !s.isBareGlobal), SimpleOk P env rc e dir s) := by
  intro ss
  induction ss with
  | nil => intro _ n _; rw [simples_nil]; simp
  | cons s ss ih =>
    intro hg n hn
    obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by simp only [cmpCost] at hn; omega⟩
    have ih := ih (fun h a ha => hg h a (List.mem_cons_of_mem _ ha)) n (by simp only [cmpCost, cT] at hn ⊢; omega)
    by_cases hb : s.isBareGlobal = true
    · have : s = .pc "global" none := by
        unfold Simple.isBareGlobal at hb; split at hb
        · rfl
        · simp at hb
      subst this
      rw [simples_block]
      simp [hb]
    · have hb' : (!s.isBareGlobal) = true := by simpa using hb
      rw [List.takeWhile_cons_of_pos (p := fun s : Simple => !s.isBareGlobal) hb', List.forall_mem_cons, ← ih]
      by_cases hsp : special s = false
      · rw [simples_basic P env n r rc e dir ss s hsp]
        have hS : SimpleOk P env rc e dir s ↔ basicOk P e s = true := by
          cases s with
          | nest => simp [special] at hsp
          | pc x a =>
            cases a with
            | none =>
              have : x ≠ "global" := by simpa [special] using hsp
              simp [SimpleOk, this]
            | some a =>
              simp only [special, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsp
              obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hsp
              simp [SimpleOk, h1, h2, h3, h4, h5]
          | _ => rfl
        rw [hS]
        cases basicOk P e s <;> simp
      · have arg : ∀ x a, s = .pc x (some a) → ∀ c ∈ a,
            gCost rc + cR (rCost rc.tail) (gCost rc) (truncate env c) + 24 ≤ n := by
          intro x a hs c hc
          have h1 := cL_mem (rCost rc.tail) (gCost rc) hc
          have h2 := cR_truncate (rCost rc.tail) (gCost rc) env c
          subst hs
          simp only [cmpCost, cT, cS] at hn
          omega
        cases s with
        | pc x a =>
          cases a with
          | none =>
            obtain rfl : x = "global" := by simpa [special] using hsp
            simp [Simple.isBareGlobal] at hb
          | some a =>
            have harg := arg x a rfl
            simp only [special, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hsp
            rcases hsp with (((rfl | rfl) | rfl) | rfl) | rfl
            · rw [simples_has, someOf_iff a _ (HasOk P env rc e)
                (fun c hc => hasArg_iff (by have := harg c hc; omega) e)]
              simp [SimpleOk]
            · have hlen : ¬ r.sels.length = 1 := fun h => hg h a (by simp)
              rw [simples_global]
              simp [SimpleOk, hlen]
            · rw [simples_not]; simp [SimpleOk]
            all_goals
              rw [simples_is _ _ _ _ _ _ _ _ _ (by simp), someOf_iff a _ (IsOk P env rc e)
                (fun c hc => argRes_iff (by have := harg c hc; rw [selCost]; omega) e)]
              simp [SimpleOk]
        | nest =>
          match rc, hn with
          | [], hn => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; simp [SimpleOk]
          | [_], hn => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; simp [SimpleOk]
          | q :: parent :: prc, hn =>
            rw [simples_nest, someOf_iff parent _ (ParentOk P env (parent :: prc) e dir)]
            · simp [SimpleOk]
            · intro c hc
              have h1 := cL_mem (rCost prc) (gCost (parent :: prc)) hc
              simp only [cmpCost, cT, cS, List.tail_cons, rCost] at hn
              exact nestArg_iff (by simp only [List.tail_cons]; omega) e dir
        | _ => simp [special] at hsp

/-- `:global(...)` with arguments is the whole relative selector (step 1.c.ii of
    sec-relativeselectormightapply). -/
def loneGlobal (r : Rel) : Prop := ∃ a, r.sels = [.pc "global" (some a)]

/-- **RelativeSelectorMightApply** (sec-relativeselectormightapply): a relative selector might match an
    element exactly when each of its simple selectors, up to a bare `:global`, allows it. -/
theorem might_iff (rc : RCtx) (r : Rel) (e : TRef) (dir : Dir) (hg : ¬ loneGlobal r) :
    Might P env rc r e dir ↔ ∀ s ∈ r.sels.takeWhile (fun s => !s.isBareGlobal), SimpleOk P env rc e dir s := by
  unfold Might
  rw [Nat.add_comm, mightApplyP]
  refine simples_iff r rc e dir r.sels ?_ _ (Nat.le_refl _)
  intro h1 a ha
  apply hg
  match hs : r.sels with
  | [] => rw [hs] at h1; simp at h1
  | [s] => rw [hs] at ha; simp only [List.mem_singleton] at ha; exact ⟨a, by rw [hs, ha]⟩
  | _ :: _ :: _ => rw [hs] at h1; simp at h1

/-- A `:global(...)` that is a whole relative selector might match what the first selector of its argument
    list might match (step 1.c.ii of sec-relativeselectormightapply). -/
theorem might_global (rc : RCtx) (i : Nat) (k : Option Comb) (c : Cx) (cs : List Cx) (e : TRef) (dir : Dir) :
    Might P env rc ⟨i, k, [.pc "global" (some (c :: cs))]⟩ e dir ↔ Applies P env rc c.rels e .bwd := by
  unfold Might Applies
  have hc : cmpCost rc [Simple.pc "global" (some (c :: cs))] =
      (24 + gCost rc + cL (rCost rc.tail) (gCost rc) (c :: cs)) + 1 := by
    simp only [cmpCost, cT, cS]; omega
  have h1 := cL_mem (rCost rc.tail) (gCost rc) (List.mem_cons_self (a := c) (l := cs))
  rw [Nat.add_comm, mightApplyP]
  simp only [hc, simples_global, List.length_singleton, ↓reduceIte]
  rw [apply_fuel (by rw [selCost]; omega)]

/-! ## The requirements on pseudo-classes and nesting -/

/-- The relative selector has no bare `:global` (`:global` followed by other simple selectors starts a
    global block, and Truncate removes it, sec-matchingselectors). -/
def noBlock (l : List Simple) : Prop := ∀ s ∈ l, s.isBareGlobal = false

theorem might_split (rc : RCtx) (i : Nat) (k : Option Comb) (A B : List Simple) (s : Simple) (e : TRef) (dir : Dir)
    (hA : noBlock A) (hB : noBlock B) (hs : s.isBareGlobal = false) (hg : A = [] → B = [] → ∀ a, s ≠ .pc "global" (some a)) :
    Might P env rc ⟨i, k, A ++ s :: B⟩ e dir ↔
      SimpleOk P env rc e dir s ∧ ∀ x ∈ A ++ B, SimpleOk P env rc e dir x := by
  have hl : ¬ loneGlobal ⟨i, k, A ++ s :: B⟩ := by
    rintro ⟨a, ha⟩
    simp only at ha
    cases A with
    | nil => simp only [List.nil_append, List.cons.injEq] at ha; exact hg rfl ha.2 a ha.1
    | cons x A => simp at ha
  rw [might_iff rc _ e dir hl]
  have ht : (A ++ s :: B).takeWhile (fun s => !s.isBareGlobal) = A ++ s :: B := by
    have self : ∀ l : List Simple, (∀ x ∈ l, (!x.isBareGlobal) = true) → l.takeWhile (fun s => !s.isBareGlobal) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro h
        rw [List.takeWhile_cons_of_pos (p := fun s : Simple => !s.isBareGlobal) (h x (by simp)),
          ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    apply self
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · simp [hA x h]
    · rcases List.mem_cons.mp h with rfl | h
      · simp [hs]
      · simp [hB x h]
  rw [ht]
  constructor
  · intro h
    exact ⟨h s (by simp), fun x hx => h x (by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with h | h
    · exact h2 x (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact h1
      · exact h2 x (List.mem_append_right _ h)

/-- **`:has(...)`** (css.analysis.has), in any place of a compound selector `A :has(a) B`: the compound might
    match `e` exactly when the other simple selectors allow it and one of the arguments might match a
    descendant of `e`, or, for an argument that begins with a combinator, a child or a following sibling of
    `e`; or is global; or, in a global context, might match from `e` itself. -/
theorem has_iff (rc : RCtx) (i : Nat) (k : Option Comb) (A B : List Simple) (a : List Cx) (e : TRef) (dir : Dir)
    (hA : noBlock A) (hB : noBlock B) :
    Might P env rc ⟨i, k, A ++ .pc "has" (some a) :: B⟩ e dir ↔
      (∃ c ∈ a, HasOk P env rc e c) ∧ ∀ x ∈ A ++ B, SimpleOk P env rc e dir x := by
  rw [might_split rc i k A B _ e dir hA hB rfl (by simp)]
  simp [SimpleOk]

/-- **`:has(...)` of single selectors** (css.analysis.has): an argument that is one relative selector `r`,
    not global, makes `:has(...)` match `e` exactly when `r` might match some descendant of `e` (no
    combinator), a child (`>`), a possible following sibling (`+`, `~`), or, in a global context, `e`
    itself. -/
theorem has_single (rc : RCtx) (e : TRef) (c : Cx) (r : Rel) (ht : truncate env c = [r]) :
    HasOk P env rc e c ↔
      (InGlobalContext env rc ∧ Might P env rc r e .fwd) ∨
      (match r.comb with
        | none | some .desc => ∃ p ∈ descendantElements e false, Might P env rc r p .fwd
        | some .child => ∃ p ∈ descendantElements e true, Might P env rc r p .fwd
        | some .column => True
        | some k => (∃ p b, (Sib.el p, b) ∈ P.sib .fwd (k == .next) e.ctx ∧ Might P env rc r p .fwd) ∨
            (r.isGlobal = true ∧ ∃ b, (Sib.comp, b) ∈ P.sib .fwd (k == .next) e.ctx)) := by
  have h1 : ∀ p, Applies P env rc [r] p .fwd ↔ Might P env rc r p .fwd := by
    intro p; rw [applies_fwd]; simp
  unfold HasOk
  rw [ht]
  simp only [h1]
  apply or_congr Iff.rfl
  unfold After
  cases r.comb with
  | none => simp only [Option.getD_none, h1]
  | some k =>
    cases k with
    | desc | child => simp only [Option.getD_some, h1]
    | column => simp
    | _ =>
      simp only [Option.getD_some, h1]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨q, b, h, h2, h3⟩
        simp only [List.cons.injEq, and_true] at h
        subst h; exact ⟨h2, b, h3⟩
      · rintro ⟨h2, b, h3⟩; exact ⟨r, b, rfl, h2, h3⟩

/-- **`:is(...)` and `:where(...)`** (css.analysis.is-where), in any place of a compound selector: the
    compound might match `e` exactly when the other simple selectors allow it and one of the arguments is
    global, might match `e`, or has more than one relative selector. -/
theorem is_where_iff (rc : RCtx) (i : Nat) (k : Option Comb) (A B : List Simple) (n : String)
    (hn : n = "is" ∨ n = "where") (a : List Cx) (e : TRef) (dir : Dir) (hA : noBlock A) (hB : noBlock B) :
    Might P env rc ⟨i, k, A ++ .pc n (some a) :: B⟩ e dir ↔
      (∃ c ∈ a, truncate env c = [] ∨ Applies P env rc (truncate env c) e .bwd ∨ 1 < c.rels.length) ∧
        ∀ x ∈ A ++ B, SimpleOk P env rc e dir x := by
  rw [might_split rc i k A B _ e dir hA hB (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> simp)]
  rcases hn with rfl | rfl <;> simp [SimpleOk, IsOk]

/-- **`:not(...)` prevents nothing** (css.analysis.not): with `:not(a)` in any place, whatever its arguments,
    the compound might match exactly when the other simple selectors allow it. -/
theorem not_iff (rc : RCtx) (i : Nat) (k : Option Comb) (A B : List Simple) (a : List Cx) (e : TRef) (dir : Dir)
    (hA : noBlock A) (hB : noBlock B) :
    Might P env rc ⟨i, k, A ++ .pc "not" (some a) :: B⟩ e dir ↔ ∀ x ∈ A ++ B, SimpleOk P env rc e dir x := by
  rw [might_split rc i k A B _ e dir hA hB rfl (by simp)]
  simp [SimpleOk]

/-- **The nesting selector stands for the selectors of the parent rule** (css.analysis.nesting), in any place
    of a compound selector of a nested rule: the compound might match `e` exactly when the other simple
    selectors allow it and some complex selector of the parent rule might match `e` (with the selectors of
    the rules around it), or is global. -/
theorem nest_iff (q parent : List Cx) (prc : RCtx) (i : Nat) (k : Option Comb) (A B : List Simple) (e : TRef)
    (dir : Dir) (hA : noBlock A) (hB : noBlock B) :
    Might P env (q :: parent :: prc) ⟨i, k, A ++ .nest :: B⟩ e dir ↔
      (∃ c ∈ parent, Applies P env (parent :: prc) (matchingSelectors env (parent :: prc) c) e dir ∨
        ∀ r ∈ c.rels, Glob env (parent :: prc) r) ∧
      ∀ x ∈ A ++ B, SimpleOk P env (q :: parent :: prc) e dir x := by
  rw [might_split _ i k A B _ e dir hA hB rfl (by simp)]
  simp [SimpleOk, ParentOk]

/-! ## Nested rules without a nesting selector -/

/-- A relative selector that Truncate cuts at (step 1 of sec-matchingselectors, Truncate). -/
def keeps (env : Env) (r : Rel) : Bool := !env.globalLike r && !r.startsBlock && !r.isGlobal

/-- Step 3 of Truncate (sec-matchingselectors): of a relative selector with `:root` that is not global-like
    only the `:has(...)` are kept. -/
def rootHas (env : Env) (r : Rel) : Rel :=
  if r.sels.any (Simple.isPC "root") && !env.globalLike r then { r with sels := r.sels.filter (Simple.isPC "has") } else r

/-- Truncate (sec-matchingselectors) in terms of `keeps` and `rootHas`. -/
theorem truncate_eq (env : Env) (i : Nat) (l : List Rel) : truncate env ⟨i, l⟩ =
    match ((l.zipIdx 0).filter (fun x => keeps env x.1)).getLast?.map (·.2) with
    | none => []
    | some m => (l.take (m + 1)).map (rootHas env) := rfl

theorem lastKeep (p : Rel → Bool) : ∀ (l : List Rel) (n : Nat),
    (((l.zipIdx n).filter (fun x => p x.1)).getLast?.map (·.2)) =
      (((l.zipIdx 0).filter (fun x => p x.1)).getLast?.map (·.2)).map (· + n) := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons x l ih =>
    intro n
    have h1 := ih (n + 1)
    have h2 := ih 1
    have step : ∀ k, (((x :: l).zipIdx k).filter (fun x => p x.1)).getLast?.map (·.2) =
        match ((l.zipIdx (k + 1)).filter (fun x => p x.1)).getLast?.map (·.2) with
        | some m => some m
        | none => if p x then some k else none := by
      intro k
      rw [List.zipIdx_cons, List.filter_cons]
      cases h : p x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ((l.zipIdx (k + 1)).filter (fun x => p x.1)).getLast? <;> rfl
      | true =>
        simp only [↓reduceIte, List.getLast?_cons, Option.map_some]
        cases ((l.zipIdx (k + 1)).filter (fun x => p x.1)).getLast? <;> rfl
    rw [step, step, h1, Nat.zero_add, h2]
    cases ((l.zipIdx 0).filter (fun x => p x.1)).getLast?.map (·.2) with
    | none => cases p x <;> simp
    | some m => simp; omega

/-- Truncate, from the left (sec-matchingselectors). -/
theorem truncate_step (env : Env) (i j : Nat) (x : Rel) (l : List Rel) :
    truncate env ⟨j, x :: l⟩ =
      if truncate env ⟨i, l⟩ = [] then (if keeps env x then [rootHas env x] else [])
      else rootHas env x :: truncate env ⟨i, l⟩ := by
  rw [truncate_eq, truncate_eq, List.zipIdx_cons, List.filter_cons]
  have hk := lastKeep (keeps env) l 1
  rw [Nat.zero_add]
  cases h0 : ((l.zipIdx 0).filter (fun x => keeps env x.1)).getLast?.map (·.2) with
  | none =>
    rw [h0] at hk
    simp only [Option.map_none, Option.map_eq_none_iff, List.getLast?_eq_none_iff] at hk
    rw [hk]
    cases keeps env x <;> simp
  | some m =>
    rw [h0] at hk
    simp only [Option.map_some] at hk
    have hne : l ≠ [] := by rintro rfl; simp at h0
    have h1 : ((if keeps env x = true then (x, 0) :: (l.zipIdx 1).filter (fun x => keeps env x.1)
        else (l.zipIdx 1).filter (fun x => keeps env x.1)).getLast?.map (·.2)) = some (m + 1) := by
      cases keeps env x with
      | false => simpa using hk
      | true =>
        simp only [↓reduceIte, List.getLast?_cons, Option.map_some, Option.some.injEq]
        cases h3 : ((l.zipIdx 1).filter (fun x => keeps env x.1)).getLast? with
        | none => rw [h3] at hk; simp at hk
        | some z => rw [h3] at hk; simpa using hk
    simp only [h1]
    obtain ⟨y, ys, rfl⟩ : ∃ y ys, l = y :: ys := by
      cases l with
      | nil => exact absurd rfl hne
      | cons y ys => exact ⟨y, ys, rfl⟩
    simp

theorem truncate_cons (env : Env) (i j : Nat) (x : Rel) (l : List Rel) (h : truncate env ⟨i, l⟩ ≠ []) :
    truncate env ⟨j, x :: l⟩ = rootHas env x :: truncate env ⟨i, l⟩ := by
  rw [truncate_step env i, ite_eq_right h]

/-- The complex selector `c` with `&` written before it: `& c`, or `& k c` if `c` begins with a combinator
    `k` (css.analysis.nesting). -/
def withNest (c : Cx) : Cx :=
  match c.rels with
  | [] => c
  | r :: rs => ⟨c.id, nestRel :: { r with comb := r.comb.orElse fun _ => some .desc } :: rs⟩

/-- **A nested selector without `&` is a descendant of the parent rule's selectors**
    (css.analysis.nesting): PruneStyleSheet matches a complex selector `c` of a nested rule in which no `&`
    occurs as `& c`, or `& k c` if it begins with a combinator `k`, for every rule context. (If `c` is
    global nothing is matched, step 2.a.ii of sec-prunestylesheet.) -/
theorem nested_as_preceded (q parent : List Cx) (prc : RCtx) (c : Cx)
    (hn : relsHasNest (truncate env c) = false) (ht : truncate env c ≠ []) :
    matchingSelectors env (q :: parent :: prc) c = matchingSelectors env (q :: parent :: prc) (withNest c) := by
  obtain ⟨i, rels⟩ := c
  cases rels with
  | nil => exact absurd rfl ht
  | cons r rs =>
    have hglob : ∀ k, env.globalLike { r with comb := k } = env.globalLike r := fun k => rfl
    -- the truncation of the selector with the other combinator
    have h1 : truncate env ⟨i, { r with comb := r.comb.orElse fun _ => some .desc } :: rs⟩ =
        match truncate env ⟨i, r :: rs⟩ with
        | [] => []
        | x :: xs => { x with comb := r.comb.orElse fun _ => some .desc } :: xs := by
      by_cases he : truncate env ⟨i, rs⟩ = []
      · have single : ∀ x : Rel, truncate env ⟨i, x :: rs⟩ = if keeps env x then [rootHas env x] else [] := by
          intro x; rw [truncate_step env i, ite_eq_left he]
        rw [single, single]
        have hkk : keeps env { r with comb := r.comb.orElse fun _ => some .desc } = keeps env r := rfl
        rw [hkk]
        cases keeps env r with
        | false => simp
        | true =>
          simp only [↓reduceIte, rootHas, hglob]
          split <;> rfl
      · rw [truncate_cons env i i _ rs he, truncate_cons env i i r rs he]
        simp only [rootHas, hglob]
        split <;> rfl
    obtain ⟨x, xs, hx⟩ : ∃ x xs, truncate env ⟨i, r :: rs⟩ = x :: xs := by
      cases h : truncate env ⟨i, r :: rs⟩ with
      | nil => exact absurd h ht
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hxc : x.comb = r.comb := by
      by_cases he : truncate env ⟨i, rs⟩ = []
      · rw [truncate_step env i, ite_eq_left he] at hx
        split at hx
        · simp only [List.cons.injEq] at hx
          rw [← hx.1]; unfold rootHas; split <;> rfl
        · simp at hx
      · rw [truncate_cons env i i r rs he] at hx
        simp only [List.cons.injEq] at hx
        rw [← hx.1]; unfold rootHas; split <;> rfl
    rw [hx] at h1 hn
    simp only at h1
    have h2 : truncate env (withNest ⟨i, r :: rs⟩) =
        nestRel :: { x with comb := r.comb.orElse fun _ => some .desc } :: xs := by
      unfold withNest
      simp only
      rw [truncate_cons env i i nestRel _ (by rw [h1]; simp), h1]
      rfl
    have h3 : relsHasNest (nestRel :: { x with comb := r.comb.orElse fun _ => some .desc } :: xs) = true := rfl
    unfold matchingSelectors
    simp only [hx, h2, h3, hn, List.length_cons, List.isEmpty_cons, Bool.not_false, Bool.and_true, Bool.not_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hxc]
    have : prc.length + 1 + 1 > 1 := by omega
    simp [this]

/-- `&` alone (step 1.i of sec-relativeselectormightapply): some complex selector of the parent rule might
    match the element, or is global. -/
theorem nestRel_iff (q parent : List Cx) (prc : RCtx) (e : TRef) (dir : Dir) :
    Might P env (q :: parent :: prc) nestRel e dir ↔ ∃ c ∈ parent, ParentOk P env (parent :: prc) e dir c := by
  have h := nest_iff (P := P) (env := env) q parent prc 0 none [] [] e dir (by simp [noBlock]) (by simp [noBlock])
  simpa [ParentOk, nestRel] using h

/-- **A nested rule with one compound selector** (css.analysis.nesting): for a complex selector that is one
    relative selector `r` without `&`, PruneStyleSheet accepts an element `e` exactly when `r` might match `e`
    and some selector of the parent rule might match an element ancestor of `e`, or `e`'s element parent or a
    preceding sibling if `r` begins with `>`, `+` or `~`, or is global (`Before`). -/
theorem nested_single (q parent : List Cx) (prc : RCtx) (c : Cx) (r : Rel) (ht : truncate env c = [r])
    (hn : relsHasNest [r] = false) (e : TRef) :
    Applies P env (q :: parent :: prc) (matchingSelectors env (q :: parent :: prc) c) e .bwd ↔
      Might P env (q :: parent :: prc) r e .bwd ∧
        Before P env (q :: parent :: prc) (some (r.comb.getD .desc)) [nestRel] e := by
  have hm : matchingSelectors env (q :: parent :: prc) c =
      [nestRel] ++ [{ r with comb := some (r.comb.getD .desc) }] := by
    unfold matchingSelectors
    simp only [ht, hn, List.length_cons, List.isEmpty_cons, Bool.not_false, Bool.and_true]
    have : prc.length + 1 + 1 > 1 := by omega
    simp only [this, decide_true, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
    cases r.comb <;> rfl
  rw [hm, applies_bwd, might_comb]

/-- What `Before` asks of the parent rule (css.analysis.nesting): the element ancestor, parent or sibling
    might match `&`, that is, some selector of the parent rule. -/
theorem before_nest (q parent : List Cx) (prc : RCtx) (p : TRef) :
    Applies P env (q :: parent :: prc) [nestRel] p .bwd ↔ ∃ c ∈ parent, ParentOk P env (parent :: prc) p .bwd c := by
  have h := applies_bwd (P := P) (env := env) (q :: parent :: prc) [] nestRel p
  rw [List.nil_append, nestRel_iff] at h
  rw [h]
  have : nestRel.comb = none := rfl
  rw [this]; simp [Before]

end

end SvelteStyle.Pkg17Styling05
