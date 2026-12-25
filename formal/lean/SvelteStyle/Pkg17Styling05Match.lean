/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: when a selector might match an element
  (sec-css-analysis-matching), for the results of ApplySelector and RelativeSelectorMightApply with enough
  fuel (`Applies`, `Might`): `:has(...)` (css.analysis.has), `:is(...)` and `:where(...)`
  (css.analysis.is-where), `:not(...)` (css.analysis.not), the nesting selector and nested rules
  (css.analysis.nesting). The theorems hold for every PossibleElementSiblings and PossibleAttributeValues
  (`AParams`), every element, rule context and selector.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Cost

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

section
variable (P : AParams) (env : Env)

/-! ## ApplySelector with enough fuel -/

/-- ApplySelector(l, rule, e, dir, 0, |l|) with enough fuel, for a rule with the rule context `rc`
    (sec-applyselector). -/
def applyC (rc : RCtx) (l : List Rel) (e : TRef) (dir : Dir) : Bool × Marks :=
  applySelectorP P env (selCost rc l) l rc e dir 0 l.length

/-- The selectors `l` might match the element `e` (sec-applyselector): the last of them and, before it,
    the others (~backward~), or the first of them and, after or below it, the others (~forward~). -/
def Applies (rc : RCtx) (l : List Rel) (e : TRef) (dir : Dir) : Prop := (applyC P env rc l e dir).1 = true

/-- The relative selector `r` might match the element `e` (sec-relativeselectormightapply), with enough
    fuel. -/
def Might (rc : RCtx) (r : Rel) (e : TRef) (dir : Dir) : Prop :=
  (mightApplyP P env (1 + cmpCost rc r.sels) r rc e dir).1 = true

/-- IsGlobalForMatching(r, rule) (sec-everyisglobal), with enough fuel. -/
def Glob (rc : RCtx) (r : Rel) : Prop := isGlobalFM env (1 + cT (gCost rc.tail) 0 r.sels) r rc = true

variable {P env}

theorem range_all (l : List Rel) : range l 0 l.length = l := by simp [range]

theorem apply_fuel {n : Nat} {rc : RCtx} {l : List Rel} (h : selCost rc l ≤ n) (e : TRef) (dir : Dir) :
    applySelectorP P env n l rc e dir 0 l.length = applyC P env rc l e dir :=
  (all_stable P env n _).1 l rc e dir 0 l.length (Nat.le_refl _) (by rw [range_all]; exact h)
    (by rw [range_all]; exact Nat.le_refl _)

theorem might_fuel {n : Nat} {rc : RCtx} {r : Rel} (h : 1 + cmpCost rc r.sels ≤ n) (e : TRef) (dir : Dir) :
    (mightApplyP P env n r rc e dir).1 = true ↔ Might P env rc r e dir := by
  unfold Might
  rw [(all_stable P env n _).2.2.1 r rc e dir h (Nat.le_refl _)]

theorem glob_fuel {n : Nat} {rc : RCtx} {r : Rel} (h : 1 + cT (gCost rc.tail) 0 r.sels ≤ n) :
    isGlobalFM env n r rc = true ↔ Glob env rc r := by
  unfold Glob
  rw [global_stable env n _ r rc h (Nat.le_refl _)]

theorem glob_all {n : Nat} {rc : RCtx} {l : List Rel} (h : cR (rCost rc.tail) (gCost rc) l ≤ n) :
    (l.all fun q => isGlobalFM env n q rc) = true ↔ ∀ q ∈ l, Glob env rc q := by
  rw [List.all_eq_true]
  have key : ∀ q ∈ l, 1 + cT (gCost rc.tail) 0 q.sels ≤ n := by
    intro q hq
    have h1 := cR_mem (gCost rc.tail) 0 hq
    have h2 := cR_mono (gCost_le rc.tail) (Nat.zero_le (gCost rc)) l
    omega
  exact ⟨fun h' q hq => (glob_fuel (key q hq)).mp (h' q hq), fun h' q hq => (glob_fuel (key q hq)).mpr (h' q hq)⟩

/-- ApplySelector and ApplyCombinator only look at the relative selectors from `frm` to `to`
    (sec-applyselector). -/
theorem slice (n : Nat) : ∀ (l l' : List Rel) (frm to frm' to' : Nat), to ≤ l.length → to' ≤ l'.length →
    range l frm to = range l' frm' to' → ∀ rc dir,
    (∀ e, applySelectorP P env n l rc e dir frm to = applySelectorP P env n l' rc e dir frm' to') ∧
    (∀ r e, applyCombinatorP P env n r l frm to rc e dir = applyCombinatorP P env n r l' frm' to' rc e dir) := by
  induction n with
  | zero => intros; exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro l l' frm to frm' to' h1 h2 hr rc dir
    have hlen : to - frm = to' - frm' := by
      have := congrArg List.length hr
      simp only [range, List.length_take, List.length_drop] at this
      omega
    constructor
    · intro e
      rw [applySelectorP.eq_def, applySelectorP.eq_def]
      by_cases hlt : to ≤ frm
      · have : to' ≤ frm' := by omega
        simp only [hlt, this, ↓reduceIte]
      · have hlt' : ¬ to' ≤ frm' := by omega
        obtain ⟨a, b, ha, hra, hb, hrb⟩ := range_split l frm to (by omega) h1
        obtain ⟨a', b', ha', hra', hb', hrb'⟩ := range_split l' frm' to' (by omega) h2
        simp only [hlt, hlt', ↓reduceIte]
        cases dir with
        | fwd =>
          rw [hra, hra'] at hr
          simp only [List.cons.injEq] at hr
          obtain ⟨rfl, hr⟩ := hr
          simp only [ha, ha', Option.getD_some, (ih l l' (frm + 1) to (frm' + 1) to' h1 h2 hr rc .fwd).2]
        | bwd =>
          rw [hrb, hrb'] at hr
          have hbb := List.append_inj' hr rfl
          simp only [List.cons.injEq, and_true] at hbb
          obtain ⟨hr1, rfl⟩ := hbb
          simp only [hb, hb', Option.getD_some,
            (ih l l' frm (to - 1) frm' (to' - 1) (by omega) (by omega) hr1 rc .bwd).2]
    · intro r e
      have hA := fun e' => (ih l l' frm to frm' to' h1 h2 hr rc dir).1 e'
      have hE : everyIsGlobal env n l frm to rc = everyIsGlobal env n l' frm' to' rc := by
        have : (l.drop frm).take (to - frm) = (l'.drop frm').take (to' - frm') := hr
        unfold everyIsGlobal; rw [this]
      by_cases hlt : to ≤ frm
      · have hlt' : ¬ frm' < to' := by omega
        have hlt : ¬ frm < to := by omega
        have h1 : (to - frm == 1) = false := by simp; omega
        have h2 : (to' - frm' == 1) = false := by simp; omega
        rw [applyCombinatorP.eq_def, applyCombinatorP.eq_def]
        cases dir <;> simp only [hA, hE, hlt, hlt', h1, h2, Bool.false_and, ↓reduceIte] <;> cases r.comb <;> rfl
      · obtain ⟨a, b, ha, hra, hb, hrb⟩ := range_split l frm to (by omega) h1
        obtain ⟨a', b', ha', hra', hb', hrb'⟩ := range_split l' frm' to' (by omega) h2
        rw [hra, hra'] at hr
        simp only [List.cons.injEq] at hr
        obtain ⟨rfl, hr⟩ := hr
        have hlt' : frm' < to' := by omega
        have hlt : frm < to := by omega
        rw [applyCombinatorP.eq_def, applyCombinatorP.eq_def]
        cases dir <;> simp only [hA, hE, hlt, hlt', ha, ha', hlen, ↓reduceIte]

/-! ## The combinators -/

variable (P env)

/-- What comes before the relative selector with the combinator `k` for an element `e`
    (sec-applycombinator, ~backward~): for the descendant combinator and `>`, an element ancestor or the
    element parent that the selectors `l` might match; for `~` and `+`, a possible preceding sibling that
    they might match, or a component or an `{@html ...}` tag if `l` is one global relative selector. If the
    selectors are global, they may match an element outside the component, so nothing is needed, except for
    `>` under an element of the component, and for `~` and `+` inside an element of the component. -/
def Before (rc : RCtx) (k : Option Comb) (l : List Rel) (e : TRef) : Prop :=
  match k with
  | none | some .column => True
  | some .desc => (∃ p ∈ ancestorElements e.ctx false, Applies P env rc l p .bwd) ∨ ∀ q ∈ l, Glob env rc q
  | some .child => (∃ p ∈ ancestorElements e.ctx true, Applies P env rc l p .bwd) ∨
      (ancestorElements e.ctx true = [] ∧ ∀ q ∈ l, Glob env rc q)
  | some k => (∃ p b, (Sib.el p, b) ∈ P.sib .bwd (k == .next) e.ctx ∧ Applies P env rc l p .bwd) ∨
      (∃ q b, l = [q] ∧ q.isGlobal = true ∧ (Sib.comp, b) ∈ P.sib .bwd (k == .next) e.ctx) ∨
      (elementParent? e.ctx = none ∧ ∀ q ∈ l, Glob env rc q)

/-- What comes after or below an element `e` for the relative selectors `l`, of which the first has the
    combinator `k` (sec-applycombinator, ~forward~): a descendant or a child element, or a possible
    following sibling, that they might match; or a component or an `{@html ...}` tag as a following
    sibling if `l` is one global relative selector. -/
def After (rc : RCtx) (k : Option Comb) (l : List Rel) (e : TRef) : Prop :=
  match k with
  | none | some .column => True
  | some .desc => ∃ p ∈ descendantElements e false, Applies P env rc l p .fwd
  | some .child => ∃ p ∈ descendantElements e true, Applies P env rc l p .fwd
  | some k => (∃ p b, (Sib.el p, b) ∈ P.sib .fwd (k == .next) e.ctx ∧ Applies P env rc l p .fwd) ∨
      (∃ q b, l = [q] ∧ q.isGlobal = true ∧ (Sib.comp, b) ∈ P.sib .fwd (k == .next) e.ctx)

variable {P env}

theorem applies_nil (rc : RCtx) (e : TRef) (dir : Dir) : ¬ Applies P env rc [] e dir := by
  simp [Applies, applyC, selCost, cR, applySelectorP]

/-- The comparisons of combinators and directions in ApplyCombinator (sec-applycombinator). -/
theorem combs : (Comb.desc == Comb.child) = false ∧ (Comb.child == Comb.child) = true ∧
    (Comb.next == Comb.next) = true ∧ (Comb.sub == Comb.next) = false ∧
    (some Comb.desc == some Comb.child) = false ∧ (some Comb.child == some Comb.child) = true ∧
    (some Comb.next == some Comb.next) = true ∧ (some Comb.sub == some Comb.next) = false ∧
    (Dir.bwd == Dir.bwd) = true ∧ (Dir.fwd == Dir.bwd) = false := by decide

theorem sib_any (sibs : List Entry) (f : TRef → Bool × Marks) (g : Bool) :
    (sibs.map fun x => match x.fst with
      | .comp => (g, ({} : Marks))
      | .el p => f p).any (·.1) = true ↔
    (∃ p b, (Sib.el p, b) ∈ sibs ∧ (f p).1 = true) ∨ (g = true ∧ ∃ b, (Sib.comp, b) ∈ sibs) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨⟨s, b⟩, hs, rfl⟩ := List.mem_map.mp hx
    cases s with
    | el p => exact Or.inl ⟨p, b, hs, h⟩
    | comp => exact Or.inr ⟨h, b, hs⟩
  · rintro (⟨p, b, hs, h⟩ | ⟨h, b, hs⟩)
    · exact ⟨_, List.mem_map.mpr ⟨_, hs, rfl⟩, h⟩
    · exact ⟨_, List.mem_map.mpr ⟨_, hs, rfl⟩, h⟩

theorem one_sel (l : List Rel) : (l.length - 0 == 1 && (l[0]?.map Rel.isGlobal).getD false) = true ↔
    ∃ q, l = [q] ∧ q.isGlobal = true := by
  match l with
  | [] => simp
  | [q] => simp
  | _ :: _ :: _ => simp

theorem comb_bwd (n : Nat) (rc : RCtx) (r : Rel) (l : List Rel) (e : TRef) (h : selCost rc l ≤ n) :
    (applyCombinatorP P env (n + 1) r l 0 l.length rc e .bwd).1 = true ↔ Before P env rc r.comb l e := by
  have hA := fun p => apply_fuel (P := P) (env := env) h p .bwd
  have hE : everyIsGlobal env n l 0 l.length rc = true ↔ ∀ q ∈ l, Glob env rc q := by
    have := glob_all (env := env) (rc := rc) (l := l) (n := n) (by unfold selCost at h; omega)
    simpa [everyIsGlobal] using this
  have hs := one_sel l
  obtain ⟨i, comb, ss⟩ := r
  rw [applyCombinatorP.eq_def]
  unfold Before
  cases comb with
  | none => simp
  | some k =>
    cases k with
    | column => simp
    | desc =>
      simp only [hA, Bool.or_eq_true, Bool.and_eq_true, hE, combs, true_and]
      simp [Applies]
    | child =>
      simp only [hA, Bool.or_eq_true, Bool.and_eq_true, hE, combs, true_and]
      simp [Applies]
    | next =>
      simp only [hA, Bool.or_eq_true, Bool.and_eq_true, hE, combs, true_and]
      refine Iff.trans (or_congr (sib_any _ (fun p => applyC P env rc l p .bwd) _) Iff.rfl) ?_
      rw [hs]
      simp only [Applies, or_assoc, Option.isNone_iff_eq_none]
      constructor
      · rintro (h | ⟨⟨q, h1, h2⟩, b, h3⟩ | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨q, b, h1, h2, h3⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro (h | ⟨q, b, h1, h2, h3⟩ | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨⟨q, h1, h2⟩, b, h3⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
    | sub =>
      simp only [hA, Bool.or_eq_true, Bool.and_eq_true, hE, combs, true_and]
      refine Iff.trans (or_congr (sib_any _ (fun p => applyC P env rc l p .bwd) _) Iff.rfl) ?_
      rw [hs]
      simp only [Applies, or_assoc, Option.isNone_iff_eq_none]
      constructor
      · rintro (h | ⟨⟨q, h1, h2⟩, b, h3⟩ | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨q, b, h1, h2, h3⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro (h | ⟨q, b, h1, h2, h3⟩ | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨⟨q, h1, h2⟩, b, h3⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem comb_fwd (n : Nat) (rc : RCtx) (r q : Rel) (l : List Rel) (e : TRef) (h : selCost rc (q :: l) ≤ n) :
    (applyCombinatorP P env (n + 1) r (q :: l) 0 (q :: l).length rc e .fwd).1 = true ↔
      After P env rc q.comb (q :: l) e := by
  obtain ⟨i, comb, ss⟩ := q
  have hA := fun p => apply_fuel (P := P) (env := env) h p .fwd
  have hs := one_sel (⟨i, comb, ss⟩ :: l)
  have hd : (Dir.fwd == Dir.bwd) = false := rfl
  rw [applyCombinatorP.eq_def]
  unfold After
  have h0 : 0 < ((⟨i, comb, ss⟩ : Rel) :: l).length := by simp
  simp only [h0, ↓reduceIte, List.getElem?_cons_zero, Option.map_some, Option.getD_some, hd, Bool.false_and,
    Bool.or_false]
  cases comb with
  | none => simp
  | some k =>
    cases k with
    | column => simp
    | desc => simp only [hA, combs]; simp [Applies]
    | child => simp only [hA, combs]; simp [Applies]
    | next =>
      simp only [hA, combs]
      simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hs
      refine Iff.trans (sib_any _ (fun p => applyC P env rc (⟨i, _, ss⟩ :: l) p .fwd) _) ?_
      rw [hs]
      simp only [Applies]
      exact or_congr Iff.rfl ⟨fun ⟨⟨q, h1, h2⟩, b, h3⟩ => ⟨q, b, h1, h2, h3⟩, fun ⟨q, b, h1, h2, h3⟩ => ⟨⟨q, h1, h2⟩, b, h3⟩⟩
    | sub =>
      simp only [hA, combs]
      simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hs
      refine Iff.trans (sib_any _ (fun p => applyC P env rc (⟨i, _, ss⟩ :: l) p .fwd) _) ?_
      rw [hs]
      simp only [Applies]
      exact or_congr Iff.rfl ⟨fun ⟨⟨q, h1, h2⟩, b, h3⟩ => ⟨q, b, h1, h2, h3⟩, fun ⟨q, b, h1, h2, h3⟩ => ⟨⟨q, h1, h2⟩, b, h3⟩⟩

/-- **ApplySelector backwards** (sec-applyselector, sec-applycombinator): the selectors `l r` might match
    `e` exactly when `r` might match it and `Before` holds for the combinator of `r` and `l`. -/
theorem applies_bwd (rc : RCtx) (l : List Rel) (r : Rel) (e : TRef) :
    Applies P env rc (l ++ [r]) e .bwd ↔ Might P env rc r e .bwd ∧ Before P env rc r.comb l e := by
  have hc : selCost rc (l ++ [r]) = selCost rc l + (4 + cT (rCost rc.tail) (gCost rc) r.sels) := by
    simp only [selCost, cR_append, cR_cons, cR]; omega
  obtain ⟨n, hn⟩ : ∃ n, selCost rc (l ++ [r]) = n + 1 + 1 := ⟨selCost rc (l ++ [r]) - 2, by omega⟩
  have hlen : (l ++ [r]).length = l.length + 1 := by simp
  have hget : (l ++ [r])[l.length]? = some r := by simp
  have hsl := (slice (P := P) (env := env) (n + 1) (l ++ [r]) l 0 l.length 0 l.length (by simp) (Nat.le_refl _)
    (by simp [range]) rc .bwd).2 r e
  have hm := might_fuel (P := P) (env := env) (n := n + 1) (rc := rc) (r := r) (by simp only [cmpCost]; omega) e .bwd
  have hb := comb_bwd (P := P) (env := env) n rc r l e (by omega)
  unfold Applies applyC
  rw [hn, applySelectorP.eq_def, hlen]
  simp only [Nat.add_sub_cancel, hget, Option.getD_some, hsl]
  rw [← hm, ← hb]
  cases (mightApplyP P env (n + 1) r rc e .bwd).1 <;> simp

/-- **ApplySelector forwards** (sec-applyselector, sec-applycombinator). -/
theorem applies_fwd (rc : RCtx) (l : List Rel) (r : Rel) (e : TRef) :
    Applies P env rc (r :: l) e .fwd ↔ Might P env rc r e .fwd ∧
      (∀ q l', l = q :: l' → After P env rc q.comb l e) := by
  have hc : selCost rc (r :: l) = selCost rc l + (4 + cT (rCost rc.tail) (gCost rc) r.sels) := by
    simp only [selCost, cR_cons]; omega
  obtain ⟨n, hn⟩ : ∃ n, selCost rc (r :: l) = n + 1 + 1 := ⟨selCost rc (r :: l) - 2, by omega⟩
  have hsl := (slice (P := P) (env := env) (n + 1) (r :: l) l 1 (l.length + 1) 0 l.length (by simp) (Nat.le_refl _)
    (by simp [range]) rc .fwd).2 r e
  have hm := might_fuel (P := P) (env := env) (n := n + 1) (rc := rc) (r := r) (by simp only [cmpCost]; omega) e .fwd
  unfold Applies applyC
  rw [hn, applySelectorP.eq_def]
  simp only [List.length_cons, Nat.zero_add, List.getElem?_cons_zero,
    Option.getD_some, hsl]
  have ha : (applyCombinatorP P env (n + 1) r l 0 l.length rc e .fwd).1 = true ↔
      ∀ q l', l = q :: l' → After P env rc q.comb l e := by
    cases l with
    | nil => rw [applyCombinatorP.eq_def]; simp
    | cons q l =>
      rw [comb_fwd n rc r q l e (by omega)]
      constructor
      · rintro h _ _ heq; cases heq; exact h
      · intro h; exact h q l rfl
  rw [← hm, ← ha]
  cases (mightApplyP P env (n + 1) r rc e .fwd).1 <;> simp

end

end SvelteStyle.Pkg17Styling05
