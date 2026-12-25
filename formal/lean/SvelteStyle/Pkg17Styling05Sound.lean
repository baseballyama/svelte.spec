/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: PruneStyleSheet marks nothing without a reason
  (sec-prunestylesheet). Every complex selector that is marked as used is used by step 1, or is global, or
  might match an element of the component, in the sense of the requirements for its place (`Why`); every
  element that is marked as scoped is an element of the component. Hence a selector that might match no
  element is reported (css.unused.in-is, css.unused.global).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Unused
import SvelteStyle.Pkg17Styling05Reach

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

section
variable (P : AParams) (env : Env) (t : List Node)

/-- Why the complex selector at the place `o` is used when step 1 of PruneStyleSheet does not say so
    (sec-prunestylesheet). In the selector list of a rule: what MatchingSelectors gives is global, or the
    selector itself is, or IsNestedInGlobalParent, or it might match an element of the component. In
    arguments: step 1 (`exempt`), or it makes `:is(...)`, `:where(...)` or `:has(...)` match an element of
    the component. -/
def Why (o : Occ) : Prop :=
  match o.path with
  | [] => (∀ q ∈ matchingSelectors env o.rc o.c, Glob env o.rc q) ∨ (∀ q ∈ o.c.rels, Glob env o.rc q) ∨
      isNestedInGlobalParent o.c o.rc = true ∨
      ∃ e ∈ elements t, ∃ dir, Applies P env o.rc (matchingSelectors env o.rc o.c) e dir
  | n :: _ => o.exempt = true ∨ ((n = "is" ∨ n = "where") ∧ ∃ e ∈ elements t, IsOk P env o.rc e o.c) ∨
      (n = "has" ∧ ∃ e ∈ elements t, HasOk P env o.rc e o.c)

/-- The relative selectors that PruneStyleSheet compares with elements for the complex selector at the place
    `o` (sec-prunestylesheet, sec-relativeselectormightapply): MatchingSelectors for an entry of the selector
    list of a rule; for an argument of `:has(...)`, what is applied to the element itself or, after `*`, below
    it; the argument of a `:global(...)` as it is; and Truncate for an argument of `:is(...)` or
    `:where(...)`. -/
def Compared (o : Occ) (l : List Rel) : Prop :=
  match o.path with
  | [] => l = matchingSelectors env o.rc o.c
  | n :: _ => (n = "has" ∧ (l = selfRels (truncate env o.c) ∨ l = belowRels (truncate env o.c))) ∨
      (n = "global" ∧ l = o.c.rels) ∨ ((n = "is" ∨ n = "where") ∧ l = truncate env o.c)

/-- The element `e` takes part in a match (css.scope.mark), for the complex selectors at the places `O`: some
    of the relative selectors that are compared for one of them, from one end of the list up to the one that is
    compared with `e` itself, might match `e` (~backward~, `e` and the elements before and around it; ~forward~,
    `e` and the elements after and in it); or one of them is an argument of `:not(...)` with several relative
    selectors, which marks the element and its ancestors without a comparison (step 1.c.iv of
    sec-relativeselectormightapply). -/
def Takes (O : List Occ) (e : TRef) : Prop :=
  (∃ o ∈ O, ∃ l, Compared env o l ∧ ∃ frm to dir, Applies P env o.rc (range l frm to) e dir) ∨
    ∃ o ∈ O, o.path.head? = some "not" ∧ 1 < o.c.rels.length

/-- Every mark has a reason: a used complex selector is one of the places `O` with `Why`, and a scoped
    element is an element of the template that takes part in a match (sec-prunestylesheet). -/
def Good (O : List Occ) (m : Marks) : Prop :=
  (∀ i ∈ m.used, ∃ o ∈ O, o.c.id = i ∧ Why P env t o) ∧ ∀ i ∈ m.els, ∃ e ∈ elements t, e.id = i ∧ Takes P env O e

variable {P env t} {O : List Occ}

theorem good_append {a b : Marks} (ha : Good P env t O a) (hb : Good P env t O b) : Good P env t O (a ++ b) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp (show i ∈ a.used ++ b.used from hi) with h | h
    · exact ha.1 i h
    · exact hb.1 i h
  · intro i hi
    rcases List.mem_append.mp (show i ∈ a.els ++ b.els from hi) with h | h
    · exact ha.2 i h
    · exact hb.2 i h

theorem good_empty : Good P env t O {} := ⟨by intro i h; simp at h, by intro i h; simp at h⟩

theorem good_foldl {β : Type} (f : Marks → β → Marks) (l : List β)
    (hf : ∀ acc, Good P env t O acc → ∀ x ∈ l, Good P env t O (f acc x)) :
    ∀ acc, Good P env t O acc → Good P env t O (l.foldl f acc) := by
  induction l with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih (fun acc h y hy => hf acc h y (List.mem_cons_of_mem _ hy)) _ (hf acc h x (by simp))

theorem good_collect {l : List (Bool × Marks)} (h : ∀ x ∈ l, Good P env t O x.2) : Good P env t O (collect l) :=
  good_foldl _ l (fun _ hacc x hx => good_append hacc (h x hx)) _ good_empty

theorem good_someOf {l : List (Bool × Marks)} {x : Bool × Marks} (h : ∀ x ∈ l, Good P env t O x.2)
    (hx : Good P env t O x.2) : Good P env t O (someOf l x).2 := by
  unfold someOf
  split
  · exact good_append (good_collect h) hx
  · exact good_collect h

theorem good_used {o : Occ} {b : Bool} (ho : o ∈ O) (h : b = true → Why P env t o) :
    Good P env t O (if b then { used := [o.c.id] } else {}) := by
  split
  · rename_i hb
    refine ⟨?_, by intro i h; simp at h⟩
    intro i hi
    simp only [List.mem_singleton] at hi
    exact ⟨o, ho, hi.symm, h hb⟩
  · exact good_empty

/-! ## The places of the selectors that a call looks at -/

/-- The rules of a rule context are rules of the style sheet (sec-style-sheet-abstract-syntax). -/
def RcOk (O : List Occ) (rc : RCtx) : Prop :=
  ∀ k sel rest, rc.drop k = sel :: rest → ∀ c ∈ sel, ⟨sel :: rest, [], false, c⟩ ∈ O

/-- The arguments of the pseudo-classes of a compound selector are in the style sheet
    (sec-style-sheet-abstract-syntax). -/
def ArgsOk (O : List Occ) (rc : RCtx) (ss : List Simple) : Prop :=
  ∀ n a, .pc n (some a) ∈ ss → ∃ path x, ∀ c ∈ a, ⟨rc, n :: path, x || n == "not", c⟩ ∈ O

theorem args_of (hO : Closed env O) {o : Occ} (ho : o ∈ O) : ∀ r ∈ o.c.rels, ArgsOk O o.rc r.sels := by
  intro r hr n a ha
  refine ⟨o.path, o.exempt || isGlobalish env r, ?_⟩
  intro c hc
  exact hO o ho _ (mem_occR.mpr ⟨r, hr, mem_occS.mpr ⟨_, ha, n, n == "not", a, rfl, mem_occL.mpr ⟨c, hc, Or.inl rfl⟩⟩⟩)

theorem args_truncate {rc : RCtx} {c : Cx} (h : ∀ r ∈ c.rels, ArgsOk O rc r.sels) :
    ∀ r ∈ truncate env c, ArgsOk O rc r.sels := by
  intro r hr n a ha
  unfold truncate at hr
  simp only at hr
  split at hr
  · simp at hr
  · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hr
    have hx := List.mem_of_mem_take hx
    refine h x hx n a ?_
    split at heq
    · subst heq; exact (List.mem_filter.mp ha).1
    · subst heq; exact ha

theorem args_matching {rc rc' : RCtx} {c : Cx} (h : ∀ r ∈ c.rels, ArgsOk O rc r.sels) :
    ∀ r ∈ matchingSelectors env rc' c, ArgsOk O rc r.sels := by
  have ht := args_truncate (env := env) h
  unfold matchingSelectors
  simp only
  split
  · split
    · rename_i r rs heq
      rw [heq] at ht
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · intro n a ha; simp [nestRel] at ha
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ht r (by simp)
        · exact ht q (by simp [hq])
    · intro q hq; simp at hq
  · exact ht

mutual

theorem deep_occ (env : Env) (rc : RCtx) : ∀ (l : List Cx) (path : List String), path ≠ [] →
    ∀ i ∈ usedDeep l, ∃ o ∈ occL env rc path true l, o.c.id = i ∧ o.exempt = true ∧ o.path ≠ []
  | [], _, _ => by intro i hi; simp [usedDeep] at hi
  | ⟨j, rels⟩ :: cs, path, hp => by
    intro i hi
    simp only [usedDeep, List.cons_append, List.mem_cons, List.mem_append] at hi
    simp only [occL, List.cons_append, List.mem_cons, List.mem_append]
    rcases hi with rfl | hi | hi
    · exact ⟨_, Or.inl rfl, rfl, rfl, hp⟩
    · obtain ⟨o, ho, h⟩ := deepR_occ env rc rels path hp i hi
      exact ⟨o, Or.inr (Or.inl ho), h⟩
    · obtain ⟨o, ho, h⟩ := deep_occ env rc cs path hp i hi
      exact ⟨o, Or.inr (Or.inr ho), h⟩

theorem deepR_occ (env : Env) (rc : RCtx) : ∀ (l : List Rel) (path : List String), path ≠ [] →
    ∀ i ∈ usedDeep.usedRels l, ∃ o ∈ occR env rc path true l, o.c.id = i ∧ o.exempt = true ∧ o.path ≠ []
  | [], _, _ => by intro i hi; simp [usedDeep.usedRels] at hi
  | ⟨_, _, sels⟩ :: rs, path, hp => by
    intro i hi
    simp only [usedDeep.usedRels, List.mem_append] at hi
    simp only [occR, List.mem_append, Bool.true_or]
    rcases hi with hi | hi
    · obtain ⟨o, ho, h⟩ := deepS_occ env rc sels path hp i hi
      exact ⟨o, Or.inl ho, h⟩
    · obtain ⟨o, ho, h⟩ := deepR_occ env rc rs path hp i hi
      exact ⟨o, Or.inr ho, h⟩

theorem deepS_occ (env : Env) (rc : RCtx) : ∀ (l : List Simple) (path : List String), path ≠ [] →
    ∀ i ∈ usedDeep.usedSels l, ∃ o ∈ occS env rc path true l, o.c.id = i ∧ o.exempt = true ∧ o.path ≠ []
  | [], _, _ => by intro i hi; simp [usedDeep.usedSels] at hi
  | .pc n (some a) :: ss, path, hp => by
    intro i hi
    simp only [usedDeep.usedSels, List.mem_append] at hi
    simp only [occS, List.mem_append, Bool.true_or]
    rcases hi with hi | hi
    · obtain ⟨o, ho, h⟩ := deep_occ env rc a (n :: path) (by simp) i hi
      exact ⟨o, Or.inl ho, h⟩
    · obtain ⟨o, ho, h⟩ := deepS_occ env rc ss path hp i hi
      exact ⟨o, Or.inr ho, h⟩
  | .pe n (some a) :: ss, path, hp => by
    intro i hi
    simp only [usedDeep.usedSels, List.mem_append] at hi
    simp only [occS, List.mem_append]
    rcases hi with hi | hi
    · obtain ⟨o, ho, h⟩ := deep_occ env rc a (("::" ++ n) :: path) (by simp) i hi
      exact ⟨o, Or.inl ho, h⟩
    · obtain ⟨o, ho, h⟩ := deepS_occ env rc ss path hp i hi
      exact ⟨o, Or.inr ho, h⟩
  | .pc _ none :: ss, path, hp | .pe _ none :: ss, path, hp | .nest :: ss, path, hp | .type .. :: ss, path, hp
  | .id _ :: ss, path, hp | .cls _ :: ss, path, hp | .attr .. :: ss, path, hp | .nth _ :: ss, path, hp
  | .pct _ :: ss, path, hp | .scope :: ss, path, hp => by
    intro i hi
    simp only [usedDeep.usedSels] at hi
    simp only [occS]
    exact deepS_occ env rc ss path hp i hi

end

theorem good_not (hO : Closed env O) {rc : RCtx} {e : TRef} (he : InT t e) {a : List Cx} {path : List String}
    (ha : ∀ c ∈ a, (⟨rc, "not" :: path, true, c⟩ : Occ) ∈ O) : Good P env t O (notMarks env e a) := by
  have hels : ∀ c ∈ a, 1 < c.rels.length →
      ∀ i ∈ (e :: elementAncestors e.ctx).map TRef.id, ∃ x ∈ elements t, x.id = i ∧ Takes P env O x := by
    intro c hc hlen i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    refine ⟨x, ?_, rfl, Or.inr ⟨_, ha c hc, rfl, hlen⟩⟩
    rw [mem_elements]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact ancestors_in false e.ctx e.node he.1 x hx
  unfold notMarks
  apply good_foldl
  · intro acc hacc c hc
    refine good_append hacc ?_
    split
    · rename_i hlen; exact ⟨by intro i h; simp at h, hels c hc hlen⟩
    · exact good_empty
  · refine ⟨?_, by intro i h; simp at h⟩
    intro i hi
    obtain ⟨o, ho, hid, hex, hpath⟩ := deep_occ env rc a ("not" :: path) (by simp) i hi
    have hmem : o ∈ O := by
      obtain ⟨c, hc, rfl | h⟩ := mem_occL.mp ho
      · exact ha c hc
      · exact hO _ (ha c hc) o h
    refine ⟨o, hmem, hid, ?_⟩
    unfold Why
    split
    · rename_i h; exact absurd h hpath
    · exact Or.inl hex

/-- The selectors `l` are compared for a complex selector of the places `O` in a rule with the context `rc`
    (sec-prunestylesheet). -/
def FromO (env : Env) (O : List Occ) (rc : RCtx) (l : List Rel) : Prop := ∃ o ∈ O, o.rc = rc ∧ Compared env o l

theorem range_sub {l : List Rel} {frm to : Nat} {r : Rel} (h : r ∈ range l frm to) : r ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- The marks of ApplySelector, ApplyCombinator and RelativeSelectorMightApply have reasons
    (sec-applyselector, sec-applycombinator, sec-relativeselectormightapply). -/
theorem marks_good (hS : SibsIn P t) (hO : Closed env O) : ∀ n : Nat,
    (∀ l rc e dir frm to, FromO env O rc l → InT t e → RcOk O rc → (∀ r ∈ l, ArgsOk O rc r.sels) → to ≤ l.length →
      selCost rc (range l frm to) ≤ n → Good P env t O (applySelectorP P env n l rc e dir frm to).2) ∧
    (∀ r l frm to rc e dir, FromO env O rc l → InT t e → RcOk O rc → (∀ r ∈ l, ArgsOk O rc r.sels) → to ≤ l.length →
      1 + selCost rc (range l frm to) ≤ n → Good P env t O (applyCombinatorP P env n r l frm to rc e dir).2) ∧
    (∀ r rc e dir, InT t e → RcOk O rc → ArgsOk O rc r.sels →
      1 + cmpCost rc r.sels ≤ n → Good P env t O (mightApplyP P env n r rc e dir).2) ∧
    (∀ r rc e dir ss, InT t e → RcOk O rc → ArgsOk O rc ss →
      cmpCost rc ss ≤ n → Good P env t O (simplesApplyP P env n r rc e dir ss).2) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [selCost, cmpCost] at * <;> omega
  | succ n ih =>
    obtain ⟨ihA, ihC, ihM, ihS⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l rc e dir frm to hl he hrc hargs hto hn
      have htakes : (applySelectorP P env (n + 1) l rc e dir frm to).1 = true → Takes P env O e := by
        intro h
        obtain ⟨o, ho, rfl, hc⟩ := hl
        refine Or.inl ⟨o, ho, l, hc, frm, to, dir, ?_⟩
        unfold Applies
        rw [← apply_fuel hn, ← (slice (P := P) (env := env) (n + 1) l (range l frm to) frm to 0 _ hto (Nat.le_refl _)
          (range_all _).symm o.rc dir).1 e]
        exact h
      have last : ∀ (x y : Bool × Marks) (r : Rel), ((x.1 && y.1) = true → Takes P env O e) →
          Good P env t O x.2 → Good P env t O y.2 →
          Good P env t O (x.2 ++ y.2 ++ (if (x.1 && y.1) = true then
            ({ els := [e.id], rels := if r.isOuterGlobal then [] else [r.id] } : Marks) else {})) := by
        intro x y r ht hx hy
        refine good_append (good_append hx hy) ?_
        split
        · rename_i hxy
          refine ⟨by intro i h; simp at h, ?_⟩
          intro i hi
          simp only [List.mem_singleton] at hi
          exact ⟨e, (mem_elements e).mpr he, hi.symm, ht hxy⟩
        · exact good_empty
      have cut : ∀ (b : Bool) (y : Bool × Marks), Good P env t O y.2 →
          Good P env t O (if b = true then y else (false, {})).2 := by
        intro b y hy; split
        · exact hy
        · exact good_empty
      rw [applySelectorP.eq_def] at htakes ⊢
      by_cases hlt : to ≤ frm
      · simp only [hlt, ↓reduceIte]; exact good_empty
      · simp only [hlt, ↓reduceIte] at htakes ⊢
        obtain ⟨a, b, ha, hra, hb, hrb⟩ := range_split l frm to (by omega) hto
        cases dir with
        | fwd =>
          simp only [ha, Option.getD_some] at htakes ⊢
          have hc : cR (rCost rc.tail) (gCost rc) (range l frm to) =
              4 + cT (rCost rc.tail) (gCost rc) a.sels + cR (rCost rc.tail) (gCost rc) (range l (frm + 1) to) := by
            rw [hra, cR_cons]
          simp only [selCost, hc] at hn
          exact last _ _ a htakes (ihM a rc e .fwd he hrc (hargs a (List.mem_of_getElem? ha)) (by simp only [cmpCost]; omega))
            (cut _ _ (ihC a l (frm + 1) to rc e .fwd hl he hrc hargs hto (by simp only [selCost]; omega)))
        | bwd =>
          simp only [hb, Option.getD_some] at htakes ⊢
          have hc : cR (rCost rc.tail) (gCost rc) (range l frm to) =
              cR (rCost rc.tail) (gCost rc) (range l frm (to - 1)) + (4 + cT (rCost rc.tail) (gCost rc) b.sels) := by
            rw [hrb, cR_append, cR_cons, cR, Nat.add_zero]
          simp only [selCost, hc] at hn
          exact last _ _ b htakes (ihM b rc e .bwd he hrc (hargs b (List.mem_of_getElem? hb)) (by simp only [cmpCost]; omega))
            (cut _ _ (ihC b l frm (to - 1) rc e .bwd hl he hrc hargs (by omega) (by simp only [selCost]; omega)))
    · intro r l frm to rc e dir hl he hrc hargs hto hn
      have hA := fun e' (he' : InT t e') => ihA l rc e' dir frm to hl he' hrc hargs hto (by omega)
      have hcands : ∀ adj, ∀ x ∈ (match dir with
          | .fwd => descendantElements e adj
          | .bwd => ancestorElements e.ctx adj), InT t x := by
        intro adj
        cases dir with
        | fwd => exact descendants_in he adj
        | bwd => exact ancestors_in adj e.ctx e.node he.1
      rw [applyCombinatorP.eq_def]
      simp only
      split
      · exact good_empty
      · refine good_collect ?_
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hA p (hcands _ p hp)
      · refine good_collect ?_
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hA p (hcands _ p hp)
      · refine good_collect ?_
        intro x hx
        obtain ⟨⟨s, b⟩, hp, rfl⟩ := List.mem_map.mp hx
        cases s with
        | comp => exact good_empty
        | el p => exact hA p (hS _ _ e.node e.ctx he.1 p b hp)
      · refine good_collect ?_
        intro x hx
        obtain ⟨⟨s, b⟩, hp, rfl⟩ := List.mem_map.mp hx
        cases s with
        | comp => exact good_empty
        | el p => exact hA p (hS _ _ e.node e.ctx he.1 p b hp)
      · exact good_empty
    · intro r rc e dir he hrc hargs hn
      rw [mightApplyP]
      exact ihS r rc e dir r.sels he hrc hargs (by omega)
    · intro r rc e dir ss he hrc hargs hn
      cases ss with
      | nil => rw [simples_nil]; exact good_empty
      | cons s ss =>
        have hrest := ihS r rc e dir ss he hrc (fun n a h => hargs n a (List.mem_cons_of_mem _ h))
          (by simp only [cmpCost, cT] at hn ⊢; omega)
        have full : ∀ l rc' dir', FromO env O rc' l → RcOk O rc' → (∀ r ∈ l, ArgsOk O rc' r.sels) → selCost rc' l ≤ n →
            Good P env t O (applySelectorP P env n l rc' e dir' 0 l.length).2 := by
          intro l rc' dir' h0 h1 h2 h3
          exact ihA l rc' e dir' 0 l.length h0 he h1 h2 (Nat.le_refl _) (by rw [range_all]; exact h3)
        have hel := (mem_elements e).mpr he
        have arg : ∀ x a, s = .pc x (some a) → ∀ c ∈ a,
            gCost rc + cR (rCost rc.tail) (gCost rc) (truncate env c) + 24 ≤ n ∧
            gCost rc + cR (rCost rc.tail) (gCost rc) c.rels + 24 ≤ n := by
          intro x a hs c hc
          have h1 := cL_mem (rCost rc.tail) (gCost rc) hc
          have h2 := cR_truncate (rCost rc.tail) (gCost rc) env c
          subst hs
          simp only [cmpCost, cT, cS] at hn
          omega
        by_cases hsp : special s = false
        · rw [simples_basic P env n r rc e dir ss s hsp]
          split
          · exact hrest
          · exact good_empty
        cases s with
        | pc x a =>
          cases a with
          | none =>
            obtain rfl : x = "global" := by simpa [special] using hsp
            rw [simples_block]; exact good_empty
          | some a =>
            have harg := arg x a rfl
            obtain ⟨path, ex, hpl⟩ := hargs x a (by simp)
            have hrels : ∀ c ∈ a, ∀ r ∈ c.rels, ArgsOk O rc r.sels := fun c hc => args_of hO (hpl c hc)
            simp only [special, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hsp
            rcases hsp with (((hx | hx) | hx) | hx) | hx
            · subst hx
              rw [simples_has]
              refine good_someOf ?_ hrest
              intro y hy
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have hc1 := (harg c hc).1
              have hok := hasArg_iff (P := P) (env := env) (n := n) (rc := rc) (c := c) (by omega) e
              have why : (hasArg P env n rc e c).1 = true → Why P env t ⟨rc, "has" :: path, ex || "has" == "not", c⟩ :=
                fun h => Or.inr (Or.inr ⟨rfl, e, hel, hok.mp h⟩)
              have hat := args_truncate (env := env) (hrels c hc)
              unfold hasArg at why ⊢
              cases ht : truncate env c with
              | nil =>
                rw [ht] at why
                exact good_used (b := true) (hpl c hc) why
              | cons first rest =>
                rw [ht] at hc1 why hat
                have hfirst := hat first (by simp)
                have hrst : ∀ q ∈ rest, ArgsOk O rc q.sels := fun q hq => hat q (by simp [hq])
                have e1 := full (selfRels (first :: rest)) rc .fwd ⟨_, hpl c hc, rfl, Or.inl ⟨rfl, Or.inl (by rw [ht])⟩⟩ hrc (by
                  intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact hfirst
                  · exact hrst q hq) (by rw [selfRels, selCost, cR_comb]; omega)
                have hb : selCost rc (belowRels (first :: rest)) = 19 + cR (rCost rc.tail) (gCost rc) (first :: rest) := by
                  have h : cR (rCost rc.tail) (gCost rc) (belowRels (first :: rest)) = 4 + (14 + 0 + 0) +
                    cR (rCost rc.tail) (gCost rc) ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := rfl
                  rw [selCost, h, cR_comb]; omega
                have e2 := full (belowRels (first :: rest)) rc .fwd ⟨_, hpl c hc, rfl, Or.inl ⟨rfl, Or.inr (by rw [ht])⟩⟩ hrc (by
                  intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq
                  · intro n a ha; simp [univRel] at ha
                  · rcases List.mem_cons.mp hq with rfl | hq
                    · exact hfirst
                    · exact hrst q hq) (by rw [hb]; omega)
                refine good_append (good_append ?_ e2) (good_used (hpl c hc) why)
                split
                · exact e1
                · exact good_empty
            · subst hx
              rw [simples_global]
              split
              · cases a with
                | nil => exact good_empty
                | cons c cs =>
                  have h2 := (harg c (by simp)).2
                  exact full c.rels rc .bwd ⟨_, hpl c (by simp), rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ hrc (hrels c (by simp)) (by rw [selCost]; omega)
              · exact hrest
            · subst hx
              rw [simples_not]
              exact good_append (good_not (path := path) hO he fun c hc => by simpa using hpl c hc) hrest
            all_goals
              have hx' : x = "is" ∨ x = "where" := by simp [hx]
              rw [simples_is _ _ _ _ _ _ _ _ _ hx']
              refine good_someOf ?_ hrest
              intro y hy
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have hc1 := (harg c hc).1
              have hok := argRes_iff (P := P) (env := env) (n := n) (rc := rc) (c := c) (by rw [selCost]; omega) e
              have why : (argRes P env n rc e c).1 = true → Why P env t ⟨rc, x :: path, ex || x == "not", c⟩ :=
                fun h => Or.inr (Or.inl ⟨hx', e, hel, hok.mp h⟩)
              have e1 := full (truncate env c) rc .bwd ⟨_, hpl c hc, rfl, Or.inr (Or.inr ⟨hx', rfl⟩)⟩ hrc (args_truncate (hrels c hc)) (by rw [selCost]; omega)
              have use := good_used (P := P) (env := env) (t := t) (b := true) (hpl c hc)
              unfold argRes at why ⊢
              simp only at why ⊢
              split
              · rename_i h; rw [ite_eq_left h] at why; exact use why
              · rename_i h
                rw [ite_eq_right h] at why
                split
                · rename_i h'; rw [ite_eq_left h'] at why; exact good_append e1 (use why)
                · rename_i h'
                  rw [ite_eq_right h'] at why
                  split
                  · rename_i h''; rw [ite_eq_left h''] at why; exact good_append e1 ⟨(use why).1, by intro i h; simp at h⟩
                  · exact e1
        | nest =>
          match rc, hn, hrest, hrc with
          | [], hn, hrest, hrc => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; exact hrest
          | [_], hn, hrest, hrc => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; exact hrest
          | q :: parent :: prc, hn, hrest, hrc =>
            rw [simples_nest]
            refine good_someOf ?_ hrest
            intro y hy
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
            have hpl := hrc 1 parent prc rfl c hc
            have hrc' : RcOk O (parent :: prc) := fun k sel rest h => hrc (k + 1) sel rest (by simpa using h)
            have h1 := cL_mem (rCost prc) (gCost (parent :: prc)) hc
            have h2 := cR_matching (rCost prc) (gCost (parent :: prc)) env (parent :: prc) c
            simp only [cmpCost, cT, cS, List.tail_cons, rCost] at hn
            have hok := nestArg_iff (P := P) (env := env) (n := n) (rc := parent :: prc) (c := c)
              (by simp only [List.tail_cons]; omega) e dir
            have why : (nestArg P env n (parent :: prc) e dir c).1 = true → Why P env t ⟨parent :: prc, [], false, c⟩ :=
              fun h => (hok.mp h).elim (fun h => Or.inr (Or.inr (Or.inr ⟨e, hel, dir, h⟩))) fun h => Or.inr (Or.inl h)
            have e1 := full (matchingSelectors env (parent :: prc) c) (parent :: prc) dir ⟨_, hpl, rfl, rfl⟩ hrc'
              (args_matching (args_of hO hpl)) (by simp only [selCost, List.tail_cons]; omega)
            exact good_append e1 (good_used hpl why)
        | _ => simp [special] at hsp

theorem matching_cost {rc : RCtx} {sel : List Cx} {c : Cx} (hc : c ∈ sel) :
    selCost (sel :: rc) (matchingSelectors env (sel :: rc) c) ≤ rCost (sel :: rc) := by
  have h1 := cL_mem (rCost rc) (gCost (sel :: rc)) hc
  have h2 := cR_matching (rCost rc) (gCost (sel :: rc)) env (sel :: rc) c
  simp only [selCost, List.tail_cons, rCost]; omega

/-- **The marks of PruneStyleSheet have reasons** (sec-prunestylesheet), for any part of a style sheet. -/
theorem items_good (hS : SibsIn P t) (hO : Closed env O) (hst : env.staticMarks = false) (fuel : Nat) :
    ∀ (items : List Item) (rc : RCtx), RcOk O rc → (∀ o ∈ occItems env rc items, o ∈ O) → itemsCost rc items ≤ fuel →
      Good P env t O (pruneItemsP P env fuel (elements t) rc items)
  | [], rc, _, _, _ => by rw [pruneItemsP]; exact good_empty
  | .rule sel block :: is, rc, hrc, hocc, hn => by
    simp only [itemsCost] at hn
    simp only [occItems, List.mem_append] at hocc
    have hpl : ∀ c ∈ sel, (⟨sel :: rc, [], false, c⟩ : Occ) ∈ O := fun c hc =>
      hocc _ (Or.inl (Or.inl (mem_occL.mpr ⟨c, hc, Or.inl rfl⟩)))
    have hrc' : RcOk O (sel :: rc) := by
      intro k s rest h c hc
      cases k with
      | zero => simp only [List.drop_zero, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hpl c hc
      | succ k => exact hrc k s rest (by simpa using h) c hc
    rw [pruneItemsP]
    refine good_append (good_append ?_ ?_) (items_good hS hO hst fuel is rc hrc (fun o ho => hocc o (Or.inr ho)) (by omega))
    · refine good_foldl _ sel ?_ _ good_empty
      intro acc hacc c hc
      have hcost := matching_cost (env := env) (rc := rc) hc
      refine good_foldl _ (elements t) ?_ _ (good_append hacc ?_)
      · intro acc hacc e he
        have hin := (mem_elements e).mp he
        have h1 := (marks_good hS hO fuel).1 (matchingSelectors env (sel :: rc) c) (sel :: rc) e .bwd 0 _ ⟨_, hpl c hc, rfl, rfl⟩ hin hrc'
          (args_matching (args_of hO (hpl c hc))) (Nat.le_refl _) (by rw [range_all]; omega)
        refine good_append (good_append hacc h1) (good_used (hpl c hc) ?_)
        intro h
        rw [apply_fuel (by omega)] at h
        exact Or.inr (Or.inr (Or.inr ⟨e, he, .bwd, h⟩))
      · refine ⟨?_, by intro i h; simp at h⟩
        intro i hi
        simp only [hst, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hi
        split at hi
        · rename_i h
          simp only [List.mem_singleton] at hi
          refine ⟨_, hpl c hc, hi.symm, ?_⟩
          rcases (Bool.or_eq_true _ _).mp h with h | h
          · refine Or.inl ?_
            refine (glob_all (n := fuel) ?_).mp (by simpa [everyIsGlobal] using h)
            simp only [selCost] at hcost ⊢; omega
          · exact Or.inr (Or.inr (Or.inl h))
        · simp at hi
    · split
      · exact good_empty
      · exact items_good hS hO hst fuel block (sel :: rc) hrc' (fun o ho => hocc o (Or.inl (Or.inr ho))) (by omega)
  | .at _ _ (some b) :: is, rc, hrc, hocc, hn => by
    simp only [itemsCost] at hn
    simp only [occItems, List.mem_append] at hocc
    rw [pruneItemsP]
    exact good_append (items_good hS hO hst fuel b rc hrc (fun o ho => hocc o (Or.inl ho)) (by omega))
      (items_good hS hO hst fuel is rc hrc (fun o ho => hocc o (Or.inr ho)) (by omega))
  | .at _ _ none :: is, rc, hrc, hocc, hn => by
    simp only [itemsCost] at hn
    simp only [occItems] at hocc
    simp only [pruneItemsP]
    exact items_good hS hO hst fuel is rc hrc hocc hn
  | .decl _ _ :: is, rc, hrc, hocc, hn => by
    simp only [itemsCost] at hn
    simp only [occItems] at hocc
    simp only [pruneItemsP]
    exact items_good hS hO hst fuel is rc hrc hocc hn

/-- **Every used selector is used for a reason** (sec-prunestylesheet): by step 1, or by `Why`. -/
theorem used_why {sheet : List Item} (hS : SibsIn P t) {i : Nat} (h : i ∈ (pruneU P sheet t).used) :
    i ∈ stepOne (envOf sheet false) sheet ∨
      ∃ o ∈ occItems (envOf sheet false) [] sheet, o.c.id = i ∧ Why P (envOf sheet false) t o := by
  rcases List.mem_append.mp (show i ∈ _ ++ _ from h) with h | h
  · exact Or.inr ((items_good hS (occItems_closed _ sheet []) rfl _ sheet [] (by intro k s r h; simp at h)
      (fun _ h => h) (Nat.le_refl _)).1 i h)
  · exact Or.inl h

/-- **Only elements that take part in a match are marked as scoped** (css.scope.mark): they are elements of the
    component, and the analysis found a match in which they are (`Takes`). -/
theorem els_why {sheet : List Item} (hS : SibsIn P t) {i : Nat} (h : i ∈ (pruneU P sheet t).els) :
    ∃ e ∈ elements t, e.id = i ∧ Takes P (envOf sheet false) (occItems (envOf sheet false) [] sheet) e := by
  rcases List.mem_append.mp (show i ∈ _ ++ _ from h) with h | h
  · exact (items_good (P := P) hS (occItems_closed (envOf sheet false) sheet []) rfl _ sheet []
      (by intro k s r h; simp at h) (fun _ h => h) (Nat.le_refl _)).2 i h
  · simp at h

end

end SvelteStyle.Pkg17Styling05
