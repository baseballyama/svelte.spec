/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: the warning `css_unused_selector`
  (sec-css-unused-selector-warnings) and step 1 of PruneStyleSheet (sec-prunestylesheet).

  `warnings` lists the complex selectors that are reported, in the order of the style sheet (`warnItems` of
  `SvelteStyle/Sheet.lean` only counts them), and `pruneU` is PruneStyleSheet with enough fuel and with
  step 1 at any depth (`stepOne`). The theorems: which selectors are reported (css.unused.warning), each
  entry of a list by itself (css.unused.list-entry), global selectors (css.unused.global), the arguments of
  global relative selectors (css.unused.global-arguments) and of `:not(...)` (css.analysis.not).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Pseudo

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## Step 1 of PruneStyleSheet -/

/-- The relative selector satisfies IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector
    (sec-isglobalrelativeselector, sec-isgloballikerelativeselector). -/
def isGlobalish (env : Env) (r : Rel) : Bool := r.isGlobal || env.globalLike r

mutual

/-- The fuel that is enough for the rules of the items in a rule with the context `rc` (sec-applyselector). -/
def itemsCost (rc : RCtx) : List Item → Nat
  | [] => 0
  | .rule sel block :: is => max (rCost (sel :: rc)) (max (itemsCost (sel :: rc) block) (itemsCost rc is))
  | .at _ _ (some b) :: is => max (itemsCost rc b) (itemsCost rc is)
  | _ :: is => itemsCost rc is

end

/-! ## The reported selectors -/

mutual

/-- The complex selectors of a list that are reported, with those in their arguments, in the order of the
    style sheet (sec-css-unused-selector-warnings); `box` is whether the complex selector around the
    pseudo-class is used (`none` for the selector list of a rule). -/
def wL (used : List Nat) (box : Option Bool) : List Cx → List Nat
  | [] => []
  | ⟨i, rels⟩ :: cs => (if !used.contains i && box != some false then [i] else []) ++
      wR used (used.contains i) rels ++ wL used box cs

/-- The reported selectors in the arguments of relative selectors (sec-css-unused-selector-warnings). -/
def wR (used : List Nat) (me : Bool) : List Rel → List Nat
  | [] => []
  | ⟨_, _, sels⟩ :: rs => wS used me sels ++ wR used me rs

/-- The reported selectors in the arguments of `:is(...)` and `:where(...)`
    (sec-css-unused-selector-warnings, css.unused.in-is). -/
def wS (used : List Nat) (me : Bool) : List Simple → List Nat
  | [] => []
  | .pc n (some a) :: ss => (if n == "is" || n == "where" then wL used (some me) a else []) ++ wS used me ss
  | _ :: ss => wS used me ss

end

mutual

/-- The complex selectors of the items that are reported with `css_unused_selector`, in the order of the
    style sheet (sec-css-unused-selector-warnings). -/
def wItems (used : List Nat) : List Item → List Nat
  | [] => []
  | .rule sel block :: is => wL used none sel ++ (if isGlobalBlockRule sel then [] else wItems used block) ++ wItems used is
  | .at n _ (some b) :: is => (if isKeyframes n then [] else wItems used b) ++ wItems used is
  | _ :: is => wItems used is

end

mutual

theorem wL_length (used : List Nat) : ∀ (l : List Cx) (box : Option Bool), (wL used box l).length = warnCxs used box l
  | [], box => by simp [wL, warnCxs]
  | ⟨i, rels⟩ :: cs, box => by
    have h1 := wR_length used rels (used.contains i)
    have h2 := wL_length used cs box
    simp only [wL, warnCxs, List.length_append, h1, h2]; split <;> simp

theorem wR_length (used : List Nat) : ∀ (l : List Rel) (me : Bool), (wR used me l).length = warnRels used me l
  | [], me => by simp [wR, warnRels]
  | ⟨_, _, sels⟩ :: rs, me => by
    have h1 := wS_length used sels me
    have h2 := wR_length used rs me
    simp only [wR, warnRels, List.length_append, h1, h2]

theorem wS_length (used : List Nat) : ∀ (l : List Simple) (me : Bool), (wS used me l).length = warnSels used me l
  | [], me => by simp [wS, warnSels]
  | .pc n (some a) :: ss, me => by
    have h1 := wL_length used a (some me)
    have h2 := wS_length used ss me
    simp only [wS, warnSels, List.length_append, h2]; split <;> simp [h1]
  | .pc _ none :: ss, me | .nest :: ss, me | .type .. :: ss, me | .id _ :: ss, me | .cls _ :: ss, me
  | .attr .. :: ss, me | .pe .. :: ss, me | .nth _ :: ss, me | .pct _ :: ss, me | .scope :: ss, me => by
    have h2 := wS_length used ss me
    simp only [wS, warnSels, h2]

end

theorem wItems_length (used : List Nat) : ∀ l, (wItems used l).length = warnItems used l
  | [] => by simp [wItems, warnItems]
  | .rule sel block :: is => by
    simp only [wItems, warnItems, List.length_append, wL_length, wItems_length used is]
    split <;> simp [wItems_length used block]
  | .at n _ (some b) :: is => by
    simp only [wItems, warnItems, List.length_append, wItems_length used is]
    split <;> simp [wItems_length used b]
  | .at _ _ none :: is => by simp only [wItems, warnItems, wItems_length used is]
  | .decl _ _ :: is => by simp only [wItems, warnItems, wItems_length used is]

/-! ## The places of complex selectors -/

/-- A place of a complex selector in a style sheet (sec-style-sheet-abstract-syntax): the rule context of its
    rule, the names of the pseudo-classes (`::name` for pseudo-elements) in whose arguments it is, the
    innermost first, whether it is in the arguments of a relative selector that is global or global-like or
    of `:not(...)` (`exempt`), and the complex selector. -/
structure Occ where
  rc : RCtx
  path : List String
  exempt : Bool
  c : Cx

mutual

/-- The complex selectors of a list and of their arguments, at any depth (sec-style-sheet-abstract-syntax). -/
def occL (env : Env) (rc : RCtx) (path : List String) (x : Bool) : List Cx → List Occ
  | [] => []
  | ⟨i, rels⟩ :: cs => ⟨rc, path, x, ⟨i, rels⟩⟩ :: occR env rc path x rels ++ occL env rc path x cs

/-- The complex selectors in the arguments of relative selectors (sec-style-sheet-abstract-syntax). -/
def occR (env : Env) (rc : RCtx) (path : List String) (x : Bool) : List Rel → List Occ
  | [] => []
  | ⟨i, k, sels⟩ :: rs => occS env rc path (x || isGlobalish env ⟨i, k, sels⟩) sels ++ occR env rc path x rs

/-- The complex selectors in the arguments of simple selectors (sec-style-sheet-abstract-syntax). -/
def occS (env : Env) (rc : RCtx) (path : List String) (x : Bool) : List Simple → List Occ
  | [] => []
  | .pc n (some a) :: ss => occL env rc (n :: path) (x || n == "not") a ++ occS env rc path x ss
  | .pe n (some a) :: ss => occL env rc (("::" ++ n) :: path) x a ++ occS env rc path x ss
  | _ :: ss => occS env rc path x ss

end

mutual

/-- The places of all complex selectors of the items (sec-style-sheet-abstract-syntax). -/
def occItems (env : Env) (rc : RCtx) : List Item → List Occ
  | [] => []
  | .rule sel block :: is => occL env (sel :: rc) [] false sel ++ occItems env (sel :: rc) block ++ occItems env rc is
  | .at _ _ (some b) :: is => occItems env rc b ++ occItems env rc is
  | _ :: is => occItems env rc is

end

/-- Step 1 of PruneStyleSheet (sec-prunestylesheet), for the selectors at any depth: the complex selectors
    whose relative selectors are all global or global-like (css.unused.global), those in the arguments of a
    global or global-like relative selector (css.unused.global-arguments) and those in the arguments of
    `:not(...)` (css.analysis.not) are used, whatever the elements of the component. -/
def stepOne (env : Env) (sheet : List Item) : List Nat :=
  ((occItems env [] sheet).filter fun o => o.exempt || o.c.rels.all (isGlobalish env)).map (·.c.id)

/-- PruneStyleSheet (sec-prunestylesheet), with enough fuel and with step 1 for the selectors at any
    depth. -/
def pruneU (P : AParams) (sheet : List Item) (t : List Node) : Marks :=
  pruneItemsP P (envOf sheet false) (itemsCost [] sheet) (elements t) [] sheet ++
    { used := stepOne (envOf sheet false) sheet }

/-- The complex selectors that the compiler reports with `css_unused_selector`
    (sec-css-unused-selector-warnings), without the comment before the style element. -/
def warnings (P : AParams) (sheet : List Item) (t : List Node) : List Nat := wItems (pruneU P sheet t).used sheet

/-- The complex selectors of a style sheet have different numbers (the positions in the source text,
    `Pkg17Styling01.ofSheet`; sec-style-sheet-abstract-syntax). -/
def Distinct (sheet : List Item) : Prop := ((occItems (envOf sheet false) [] sheet).map (·.c.id)).Nodup

instance (sheet : List Item) : Decidable (Distinct sheet) := inferInstanceAs (Decidable (List.Nodup _))

/-- The arguments of a simple selector: the name, whether it is `:not(...)`, and the argument list
    (sec-style-sheet-abstract-syntax). -/
def argsOf : Simple → Option (String × Bool × List Cx)
  | .pc n (some a) => some (n, n == "not", a)
  | .pe n (some a) => some ("::" ++ n, false, a)
  | _ => none

theorem mem_occS {env : Env} {rc : RCtx} {path : List String} {x : Bool} {o : Occ} : ∀ {l : List Simple},
    o ∈ occS env rc path x l ↔ ∃ s ∈ l, ∃ n b a, argsOf s = some (n, b, a) ∧ o ∈ occL env rc (n :: path) (x || b) a := by
  intro l
  induction l with
  | nil => simp [occS]
  | cons s ss ih =>
    have h : o ∈ occS env rc path x (s :: ss) ↔
        (∃ n b a, argsOf s = some (n, b, a) ∧ o ∈ occL env rc (n :: path) (x || b) a) ∨ o ∈ occS env rc path x ss := by
      cases s with
      | pc n a | pe n a =>
        cases a with
        | none => simp [occS, argsOf]
        | some a =>
          simp only [occS, argsOf, List.mem_append, Option.some.injEq, Prod.mk.injEq]
          exact or_congr ⟨fun h => ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by simpa using h⟩, fun ⟨_, _, _, ⟨h1, h2, h3⟩, h⟩ => by
            subst h1; subst h2; subst h3; simpa using h⟩ Iff.rfl
      | _ => simp [occS, argsOf]
    rw [h, ih]; simp

theorem mem_occR {env : Env} {rc : RCtx} {path : List String} {x : Bool} {o : Occ} : ∀ {l : List Rel},
    o ∈ occR env rc path x l ↔ ∃ r ∈ l, o ∈ occS env rc path (x || isGlobalish env r) r.sels := by
  intro l
  induction l with
  | nil => simp [occR]
  | cons r rs ih => obtain ⟨i, k, s⟩ := r; simp [occR, ih]

theorem mem_occL {env : Env} {rc : RCtx} {path : List String} {x : Bool} {o : Occ} : ∀ {l : List Cx},
    o ∈ occL env rc path x l ↔ ∃ c ∈ l, o = ⟨rc, path, x, c⟩ ∨ o ∈ occR env rc path x c.rels := by
  intro l
  induction l with
  | nil => simp [occL]
  | cons c cs ih => obtain ⟨i, r⟩ := c; simp [occL, ih, or_assoc]

/-- A set of places contains the arguments of its complex selectors. -/
def Closed (env : Env) (O : List Occ) : Prop := ∀ o ∈ O, ∀ y ∈ occR env o.rc o.path o.exempt o.c.rels, y ∈ O

mutual

theorem occL_closed (env : Env) (rc : RCtx) : ∀ (l : List Cx) (path : List String) (x : Bool), Closed env (occL env rc path x l)
  | [], _, _ => by intro o ho; simp [occL] at ho
  | ⟨i, rels⟩ :: cs, path, x => by
    intro o ho y hy
    simp only [occL, List.cons_append, List.mem_cons, List.mem_append] at ho ⊢
    rcases ho with rfl | ho | ho
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inl (occR_closed env rc rels path x o ho y hy))
    · exact Or.inr (Or.inr (occL_closed env rc cs path x o ho y hy))

theorem occR_closed (env : Env) (rc : RCtx) : ∀ (l : List Rel) (path : List String) (x : Bool), Closed env (occR env rc path x l)
  | [], _, _ => by intro o ho; simp [occR] at ho
  | ⟨_, _, sels⟩ :: rs, path, x => by
    intro o ho y hy
    simp only [occR, List.mem_append] at ho ⊢
    rcases ho with ho | ho
    · exact Or.inl (occS_closed env rc sels path _ o ho y hy)
    · exact Or.inr (occR_closed env rc rs path x o ho y hy)

theorem occS_closed (env : Env) (rc : RCtx) : ∀ (l : List Simple) (path : List String) (x : Bool), Closed env (occS env rc path x l)
  | [], _, _ => by intro o ho; simp [occS] at ho
  | .pc n (some a) :: ss, path, x => by
    intro o ho y hy
    simp only [occS, List.mem_append] at ho ⊢
    rcases ho with ho | ho
    · exact Or.inl (occL_closed env rc a _ _ o ho y hy)
    · exact Or.inr (occS_closed env rc ss path x o ho y hy)
  | .pe n (some a) :: ss, path, x => by
    intro o ho y hy
    simp only [occS, List.mem_append] at ho ⊢
    rcases ho with ho | ho
    · exact Or.inl (occL_closed env rc a _ _ o ho y hy)
    · exact Or.inr (occS_closed env rc ss path x o ho y hy)
  | .pc _ none :: ss, path, x | .pe _ none :: ss, path, x | .nest :: ss, path, x | .type .. :: ss, path, x
  | .id _ :: ss, path, x | .cls _ :: ss, path, x | .attr .. :: ss, path, x | .nth _ :: ss, path, x
  | .pct _ :: ss, path, x | .scope :: ss, path, x => by
    intro o ho y hy
    simp only [occS] at ho ⊢
    exact occS_closed env rc ss path x o ho y hy

end

theorem occItems_closed (env : Env) : ∀ (l : List Item) (rc : RCtx), Closed env (occItems env rc l)
  | [], _ => by intro o ho; simp [occItems] at ho
  | .rule sel block :: is, rc => by
    intro o ho x hx
    simp only [occItems, List.mem_append] at ho ⊢
    rcases ho with (ho | ho) | ho
    · exact Or.inl (Or.inl (occL_closed _ _ sel _ _ o ho x hx))
    · exact Or.inl (Or.inr (occItems_closed env block _ o ho x hx))
    · exact Or.inr (occItems_closed env is rc o ho x hx)
  | .at _ _ (some b) :: is, rc => by
    intro o ho x hx
    simp only [occItems, List.mem_append] at ho ⊢
    rcases ho with ho | ho
    · exact Or.inl (occItems_closed env b rc o ho x hx)
    · exact Or.inr (occItems_closed env is rc o ho x hx)
  | .at _ _ none :: is, rc => by
    intro o ho x hx; simp only [occItems] at ho ⊢; exact occItems_closed env is rc o ho x hx
  | .decl _ _ :: is, rc => by
    intro o ho x hx; simp only [occItems] at ho ⊢; exact occItems_closed env is rc o ho x hx

/-- Two places with the same number are the same place (sec-style-sheet-abstract-syntax). -/
theorem Distinct.inj {sheet : List Item} (h : Distinct sheet) {o o' : Occ} (ho : o ∈ occItems (envOf sheet false) [] sheet)
    (ho' : o' ∈ occItems (envOf sheet false) [] sheet) (hi : o.c.id = o'.c.id) : o = o' := by
  have key : ∀ (l : List Occ), (l.map (·.c.id)).Nodup → o ∈ l → o' ∈ l → o = o' := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro hn h1 h2
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
      · rw [e1, e2]
      · exact absurd (by rw [← hi, e1]) (hn.1 _ e2)
      · exact absurd (by rw [hi, e2]) (hn.1 _ e1)
      · exact ih hn.2 e1 e2
  exact key _ h ho ho'

/-! ## What is visited -/

/-- `Visits sheet q o`: the compiler visits the complex selector at the place `o`
    (sec-css-unused-selector-warnings), as an entry of the selector list of a rule (`q = none`), or as an
    argument of `:is(...)` or `:where(...)` in the visited complex selector at `q`. `RuleAt` skips the
    content of keyframes at-rules and the blocks of global block rules. -/
inductive Visits (sheet : List Item) : Option Occ → Occ → Prop
  | rule {rc sel block c} : RuleAt [] sheet rc sel block → c ∈ sel → Visits sheet none ⟨sel :: rc, [], false, c⟩
  | arg {q o r n a c} : Visits sheet q o → r ∈ o.c.rels → .pc n (some a) ∈ r.sels → (n = "is" ∨ n = "where") →
      c ∈ a → Visits sheet (some o) ⟨o.rc, n :: o.path, o.exempt || isGlobalish (envOf sheet false) r, c⟩

/-- A visit below a complex selector: like `Visits`, from the place `o0` (sec-css-unused-selector-warnings). -/
inductive Below (env : Env) (o0 : Occ) : Occ → Occ → Prop
  | arg {r n a c} : r ∈ o0.c.rels → .pc n (some a) ∈ r.sels → (n = "is" ∨ n = "where") → c ∈ a →
      Below env o0 o0 ⟨o0.rc, n :: o0.path, o0.exempt || isGlobalish env r, c⟩
  | deep {q o r n a c} : Below env o0 q o → r ∈ o.c.rels → .pc n (some a) ∈ r.sels → (n = "is" ∨ n = "where") → c ∈ a →
      Below env o0 o ⟨o.rc, n :: o.path, o.exempt || isGlobalish env r, c⟩

/-- The complex selector `o`, visited in `q`, is reported (css.unused.warning). -/
def Reported (used : List Nat) (q : Option Occ) (o : Occ) : Prop :=
  o.c.id ∉ used ∧ ∀ o', q = some o' → o'.c.id ∈ used

/-- One step from the outside: what is visited below `o` is an argument of `o` or is visited below one. -/
theorem Below.head {env : Env} {o q x : Occ} (h : Below env o q x) : ∃ r ∈ o.c.rels, ∃ n a c, .pc n (some a) ∈ r.sels ∧
    (n = "is" ∨ n = "where") ∧ c ∈ a ∧ ((q = o ∧ x = ⟨o.rc, n :: o.path, o.exempt || isGlobalish env r, c⟩) ∨
      Below env ⟨o.rc, n :: o.path, o.exempt || isGlobalish env r, c⟩ q x) := by
  induction h with
  | arg h1 h2 h3 h4 => exact ⟨_, h1, _, _, _, h2, h3, h4, Or.inl ⟨rfl, rfl⟩⟩
  | deep _ h1 h2 h3 h4 ih =>
    obtain ⟨r, hr, n, a, c, i1, i2, i3, i4⟩ := ih
    refine ⟨r, hr, n, a, c, i1, i2, i3, Or.inr ?_⟩
    rcases i4 with ⟨rfl, rfl⟩ | i4
    · exact .arg h1 h2 h3 h4
    · exact .deep i4 h1 h2 h3 h4

theorem Below.cons {env : Env} {o : Occ} {r : Rel} {n : String} {a : List Cx} {c : Cx} (h1 : r ∈ o.c.rels)
    (h2 : .pc n (some a) ∈ r.sels) (h3 : n = "is" ∨ n = "where") (h4 : c ∈ a) {q x : Occ}
    (h : Below env ⟨o.rc, n :: o.path, o.exempt || isGlobalish env r, c⟩ q x) : Below env o q x := by
  induction h with
  | arg i1 i2 i3 i4 => exact .deep (.arg h1 h2 h3 h4) i1 i2 i3 i4
  | deep _ i1 i2 i3 i4 ih => exact .deep ih i1 i2 i3 i4

theorem mem_wL {used : List Nat} {box : Option Bool} {i : Nat} : ∀ {l : List Cx}, i ∈ wL used box l ↔
    ∃ c ∈ l, (c.id = i ∧ i ∉ used ∧ box ≠ some false) ∨ i ∈ wR used (used.contains c.id) c.rels := by
  intro l
  induction l with
  | nil => simp [wL]
  | cons c cs ih =>
    obtain ⟨j, rels⟩ := c
    have h : (i ∈ if (!used.contains j && box != some false) = true then [j] else []) ↔
        (j = i ∧ i ∉ used ∧ box ≠ some false) := by
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at h
        simp only [List.mem_singleton]
        exact ⟨fun h' => by subst h'; exact ⟨rfl, h.1, h.2⟩, fun h' => h'.1.symm⟩
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at h
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨rfl, h1, h2⟩; exact h ⟨h1, h2⟩
    simp only [wL, List.mem_append, h, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_wR {used : List Nat} {me : Bool} {i : Nat} : ∀ {l : List Rel}, i ∈ wR used me l ↔
    ∃ r ∈ l, i ∈ wS used me r.sels := by
  intro l
  induction l with
  | nil => simp [wR]
  | cons r rs ih => obtain ⟨j, k, s⟩ := r; simp [wR, ih]

theorem mem_wS {used : List Nat} {me : Bool} {i : Nat} : ∀ {l : List Simple}, i ∈ wS used me l ↔
    ∃ n a, .pc n (some a) ∈ l ∧ (n = "is" ∨ n = "where") ∧ i ∈ wL used (some me) a := by
  intro l
  induction l with
  | nil => simp [wS]
  | cons s ss ih =>
    have hstep : i ∈ wS used me (s :: ss) ↔ (∃ n a, s = .pc n (some a) ∧ (n = "is" ∨ n = "where") ∧ i ∈ wL used (some me) a) ∨
        i ∈ wS used me ss := by
      cases s with
      | pc n a =>
        cases a with
        | none => simp [wS]
        | some a =>
          simp only [wS, List.mem_append]
          refine or_congr ?_ Iff.rfl
          constructor
          · intro h'
            split at h'
            · rename_i hn; exact ⟨n, a, rfl, by simpa using hn, h'⟩
            · simp at h'
          · rintro ⟨n', a', heq, hn, h⟩
            simp only [Simple.pc.injEq, Option.some.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            have : (n == "is" || n == "where") = true := by simpa using hn
            rw [this]; exact h
      | _ => simp [wS]
    rw [hstep, ih]
    constructor
    · rintro (⟨n, a, rfl, h⟩ | ⟨n, a, h1, h⟩)
      · exact ⟨n, a, by simp, h⟩
      · exact ⟨n, a, List.mem_cons_of_mem _ h1, h⟩
    · rintro ⟨n, a, h1, h⟩
      rcases List.mem_cons.mp h1 with h1 | h1
      · exact Or.inl ⟨n, a, h1.symm, h⟩
      · exact Or.inr ⟨n, a, h1, h⟩

theorem size_arg {c c' : Cx} {r : Rel} {n : String} {a : List Cx} (h1 : r ∈ c.rels) (h2 : .pc n (some a) ∈ r.sels)
    (h4 : c' ∈ a) : sizeOf c' < sizeOf c := by
  have i1 := List.sizeOf_lt_of_mem h1
  have i2 := List.sizeOf_lt_of_mem h2
  have i4 := List.sizeOf_lt_of_mem h4
  obtain ⟨i, rels⟩ := c
  obtain ⟨j, k, sels⟩ := r
  simp only [Cx.mk.sizeOf_spec, Rel.mk.sizeOf_spec, Simple.pc.sizeOf_spec, Option.some.sizeOf_spec] at *
  omega

/-- What is reported below a complex selector (sec-css-unused-selector-warnings). -/
theorem mem_below (env : Env) (used : List Nat) (rc : RCtx) (i : Nat) : ∀ (n : Nat) (c : Cx), sizeOf c < n → ∀ path b,
    (i ∈ wR used (used.contains c.id) c.rels ↔
      ∃ q x, Below env ⟨rc, path, b, c⟩ q x ∧ x.c.id = i ∧ Reported used (some q) x) := by
  intro n
  induction n with
  | zero => intro c h; omega
  | succ n ih =>
    intro c hs path b
    rw [mem_wR]
    simp only [mem_wS, mem_wL]
    constructor
    · rintro ⟨r, hr, m, a, h2, h3, c', h4, h | h⟩
      · refine ⟨_, _, .arg hr h2 h3 h4, h.1, by rw [show (⟨rc, m :: path, b || isGlobalish env r, c'⟩ : Occ).c.id = i from h.1]; exact h.2.1, ?_⟩
        rintro o' heq
        simp only [Option.some.injEq] at heq
        subst heq
        have := h.2.2
        simpa using this
      · have hlt : sizeOf c' < sizeOf c := size_arg hr h2 h4
        obtain ⟨q, x, hb, hx⟩ := (ih c' (by omega) (m :: path) (b || isGlobalish env r)).mp h
        exact ⟨q, x, Below.cons (o := ⟨rc, path, b, c⟩) hr h2 h3 h4 hb, hx⟩
    · rintro ⟨q, x, hb, hx, hrep⟩
      obtain ⟨r, hr, m, a, c', h2, h3, h4, ⟨rfl, rfl⟩ | hb⟩ := hb.head
      · refine ⟨r, hr, m, a, h2, h3, c', h4, Or.inl ⟨hx, by rw [← hx]; exact hrep.1, ?_⟩⟩
        have := hrep.2 _ rfl
        simpa using this
      · have hlt : sizeOf c' < sizeOf c := size_arg hr h2 h4
        exact ⟨r, hr, m, a, h2, h3, c', h4, Or.inr ((ih c' (by omega) (m :: path) (b || isGlobalish env r)).mpr ⟨q, x, hb, hx, hrep⟩)⟩

/-- The rules whose selector lists are visited (sec-css-unused-selector-warnings). -/
theorem mem_wItems {used : List Nat} {i : Nat} : ∀ (l : List Item) (rc : RCtx),
    i ∈ wItems used l ↔ ∃ rc' sel block, RuleAt rc l rc' sel block ∧ i ∈ wL used none sel
  | [], rc => by
    simp only [wItems, List.not_mem_nil, false_iff]
    rintro ⟨rc', sel, block, h, _⟩
    cases h with
    | here h => rw [rulesIn] at h; simp at h
    | nested h => rw [rulesIn] at h; simp at h
  | .rule sel block :: is, rc => by
    simp only [wItems, List.mem_append]
    rw [mem_wItems is rc]
    constructor
    · rintro ((h | h) | ⟨rc', s, b, h, hi⟩)
      · exact ⟨rc, sel, block, .here (by simp [rulesIn]), h⟩
      · split at h
        · simp at h
        · rename_i hg
          obtain ⟨rc', s, b, h, hi⟩ := (mem_wItems block (sel :: rc)).mp h
          exact ⟨rc', s, b, .nested (by simp [rulesIn]) (by simpa using hg) h, hi⟩
      · refine ⟨rc', s, b, ?_, hi⟩
        cases h with
        | here h => exact .here (by simp [rulesIn, h])
        | nested h hg h' => exact .nested (by rw [rulesIn]; exact List.mem_cons_of_mem _ h) hg h'
    · rintro ⟨rc', s, b, h, hi⟩
      cases h with
      | here h =>
        rw [rulesIn, List.mem_cons] at h
        rcases h with h | h
        · cases h; exact Or.inl (Or.inl hi)
        · exact Or.inr ⟨_, _, _, .here h, hi⟩
      | nested h hg h' =>
        rw [rulesIn, List.mem_cons] at h
        rcases h with h | h
        · cases h
          rw [hg]
          exact Or.inl (Or.inr ((mem_wItems block (sel :: rc)).mpr ⟨_, _, _, h', hi⟩))
        · exact Or.inr ⟨_, _, _, .nested h hg h', hi⟩
  | .at n p (some bl) :: is, rc => by
    simp only [wItems, List.mem_append]
    rw [mem_wItems is rc]
    constructor
    · rintro (h | ⟨rc', s, b, h, hi⟩)
      · split at h
        · simp at h
        · rename_i hk
          obtain ⟨rc', s, b, h, hi⟩ := (mem_wItems bl rc).mp h
          refine ⟨rc', s, b, ?_, hi⟩
          cases h with
          | here h => exact .here (by rw [rulesIn]; simp [hk, h])
          | nested h hg h' => exact .nested (by rw [rulesIn, List.mem_append]; left; simpa [hk] using h) hg h'
      · refine ⟨rc', s, b, ?_, hi⟩
        cases h with
        | here h => exact .here (by rw [rulesIn]; exact List.mem_append_right _ h)
        | nested h hg h' => exact .nested (by rw [rulesIn]; exact List.mem_append_right _ h) hg h'
    · rintro ⟨rc', s, b, h, hi⟩
      cases h with
      | here h =>
        rw [rulesIn, List.mem_append] at h
        rcases h with h | h
        · split at h
          · simp at h
          · rename_i hk
            rw [ite_eq_right hk]
            exact Or.inl ((mem_wItems bl rc).mpr ⟨_, _, _, .here h, hi⟩)
        · exact Or.inr ⟨_, _, _, .here h, hi⟩
      | nested h hg h' =>
        rw [rulesIn, List.mem_append] at h
        rcases h with h | h
        · split at h
          · simp at h
          · rename_i hk
            rw [ite_eq_right hk]
            exact Or.inl ((mem_wItems bl rc).mpr ⟨_, _, _, .nested h hg h', hi⟩)
        · exact Or.inr ⟨_, _, _, .nested h hg h', hi⟩
  | .at n p none :: is, rc => by
    simp only [wItems]
    rw [mem_wItems is rc]
    have hr : rulesIn (.at n p none :: is) = rulesIn is := by simp [rulesIn]
    refine exists_congr fun rc' => exists_congr fun s => exists_congr fun b => and_congr_left fun _ => ?_
    constructor
    · intro h; cases h with
      | here h => exact .here (by rw [hr]; exact h)
      | nested h hg h' => exact .nested (by rw [hr]; exact h) hg h'
    · intro h; cases h with
      | here h => exact .here (by rw [hr] at h; exact h)
      | nested h hg h' => exact .nested (by rw [hr] at h; exact h) hg h'
  | .decl p v :: is, rc => by
    simp only [wItems]
    rw [mem_wItems is rc]
    have hr : rulesIn (.decl p v :: is) = rulesIn is := by simp [rulesIn]
    refine exists_congr fun rc' => exists_congr fun s => exists_congr fun b => and_congr_left fun _ => ?_
    constructor
    · intro h; cases h with
      | here h => exact .here (by rw [hr]; exact h)
      | nested h hg h' => exact .nested (by rw [hr]; exact h) hg h'
    · intro h; cases h with
      | here h => exact .here (by rw [hr] at h; exact h)
      | nested h hg h' => exact .nested (by rw [hr] at h; exact h) hg h'

theorem Below.visits {sheet : List Item} {q0 : Option Occ} {o q x : Occ} (h : Visits sheet q0 o) (hb : Below (envOf sheet false) o q x) :
    Visits sheet (some q) x := by
  induction hb with
  | arg h1 h2 h3 h4 => exact .arg h h1 h2 h3 h4
  | deep _ h1 h2 h3 h4 ih => exact .arg ih h1 h2 h3 h4

/-- **Which selectors are reported** (css.unused.warning), for any set of used selectors: the complex
    selectors that are visited and not used, except the arguments of a pseudo-class whose complex selector
    is not used. -/
theorem reported_iff (used : List Nat) (sheet : List Item) (i : Nat) :
    i ∈ wItems used sheet ↔ ∃ q o, Visits sheet q o ∧ o.c.id = i ∧ Reported used q o := by
  rw [mem_wItems sheet []]
  constructor
  · rintro ⟨rc, sel, block, hat, hi⟩
    obtain ⟨c, hc, h | h⟩ := mem_wL.mp hi
    · exact ⟨none, _, .rule hat hc, h.1, by rw [show (⟨sel :: rc, [], false, c⟩ : Occ).c.id = i from h.1]; exact h.2.1, by simp⟩
    · obtain ⟨q, x, hb, hx⟩ := (mem_below (envOf sheet false) used (sel :: rc) i _ c (Nat.lt_succ_self _) [] false).mp h
      exact ⟨some q, x, hb.visits (.rule hat hc), hx⟩
  · rintro ⟨q, o, hv, hi, hr⟩
    have key : ∀ q o, Visits sheet q o → ∃ rc sel block c, RuleAt [] sheet rc sel block ∧ c ∈ sel ∧
        ((q = none ∧ o = ⟨sel :: rc, [], false, c⟩) ∨ ∃ q', q = some q' ∧ Below (envOf sheet false) ⟨sel :: rc, [], false, c⟩ q' o) := by
      intro q o hv
      induction hv with
      | rule h1 h2 => exact ⟨_, _, _, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      | @arg q o r n a c _ h1 h2 h3 h4 ih =>
        obtain ⟨rc, sel, block, c0, i1, i2, i3⟩ := ih
        refine ⟨rc, sel, block, c0, i1, i2, Or.inr ⟨o, rfl, ?_⟩⟩
        rcases i3 with ⟨_, rfl⟩ | ⟨q', _, hb⟩
        · exact .arg h1 h2 h3 h4
        · exact .deep hb h1 h2 h3 h4
    obtain ⟨rc, sel, block, c, h1, h2, h3⟩ := key q o hv
    refine ⟨rc, sel, block, h1, mem_wL.mpr ⟨c, h2, ?_⟩⟩
    rcases h3 with ⟨rfl, rfl⟩ | ⟨q', rfl, hb⟩
    · exact Or.inl ⟨hi, by rw [← hi]; exact hr.1, by simp⟩
    · exact Or.inr ((mem_below (envOf sheet false) used (sel :: rc) i _ c (Nat.lt_succ_self _) [] false).mpr ⟨q', o, hb, hi, hr⟩)

end SvelteStyle.Pkg17Styling05
