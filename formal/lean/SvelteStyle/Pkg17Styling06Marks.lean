/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: where the marks of PruneStyleSheet come from
  (sec-prunestylesheet), on the template with snippets. `mem_prune`: the marks are those of the entries of
  the selector lists; `apply_from`: an element is marked only if it is one that the searches reach from a
  compared element, and a complex selector only if it is in the arguments or in a parent rule;
  `subject_unused`: a selector whose subject compound might match no compared element is unused.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Analysis

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle SvelteStyle.Pkg17Styling05

/-! ## Lists of marks -/

/-- One of the three lists of marks (sec-prunestylesheet). -/
inductive Part where
  | used | els | rels

/-- The list of marks `g` (sec-prunestylesheet). -/
def Part.of (g : Part) (m : Marks) : List Nat :=
  match g with
  | .used => m.used
  | .els => m.els
  | .rels => m.rels

theorem of_append (g : Part) (a b : Marks) (i : Nat) : i ∈ g.of (a ++ b) ↔ i ∈ g.of a ∨ i ∈ g.of b := by
  cases g <;> exact List.mem_append

theorem of_empty (g : Part) (i : Nat) : ¬ i ∈ g.of ({} : Marks) := by cases g <;> simp [Part.of]

theorem mem_foldl {β : Type} (g : Part) (i : Nat) (F : Marks → β → Marks) (Q : β → Prop)
    (h : ∀ acc x, i ∈ g.of (F acc x) ↔ i ∈ g.of acc ∨ Q x) : ∀ (l : List β) (a : Marks),
    i ∈ g.of (l.foldl F a) ↔ i ∈ g.of a ∨ ∃ x ∈ l, Q x
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, mem_foldl g i F Q h l, h]
    simp [or_assoc]

theorem mem_folded (g : Part) (i : Nat) (rs : List (Bool × Marks)) :
    i ∈ g.of (rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty) ↔ ∃ x ∈ rs, i ∈ g.of x.2 := by
  rw [mem_foldl g i _ (fun x => i ∈ g.of x.2) (fun acc x => of_append g acc x.2 i)]
  simp [show ¬ i ∈ g.of Marks.empty from of_empty g i]

/-- The marks of one entry `c` of a selector list, whose rule context is `rc` (the list itself first),
    for the compared elements `els` (step 2.a of sec-prunestylesheet), as a statement. -/
def EntryMark (S : Search) (env : Env) (fuel : Nat) (els : List At) (rc : RCtx) (c : Cx) (g : Part) (i : Nat) : Prop :=
  let ms := matchingSelectors env rc c
  ((everyIsGlobal env fuel ms 0 ms.length rc = true ∨ isNestedInGlobalParent c rc = true) ∧ i ∈ g.of { used := [c.id] }) ∨
  ∃ e ∈ els, i ∈ g.of (applySelector S env fuel ms rc e .bwd 0 ms.length).2 ∨
    ((applySelector S env fuel ms rc e .bwd 0 ms.length).1 = true ∧ i ∈ g.of { used := [c.id] })

/-- The rule contexts of the rules that PruneStyleSheet visits, each with its own selector list first
    (step 2 of sec-prunestylesheet: at any depth, except inside the block of a global block rule). -/
def ctxs (rc : RCtx) : List Item → List RCtx
  | [] => []
  | .rule sel block :: is => (sel :: rc) :: (if isGlobalBlockRule sel then [] else ctxs (sel :: rc) block) ++ ctxs rc is
  | .at _ _ (some b) :: is => ctxs rc b ++ ctxs rc is
  | _ :: is => ctxs rc is

theorem entry_fold (S : Search) (env : Env) (hs : env.staticMarks = false) (fuel : Nat) (els : List At) (rc : RCtx)
    (g : Part) (i : Nat) (acc : Marks) (c : Cx) :
    i ∈ g.of (els.foldl (fun acc e =>
        let (b, k) := applySelector S env fuel (matchingSelectors env rc c) rc e .bwd 0 (matchingSelectors env rc c).length
        acc ++ k ++ (if b then { used := [c.id] } else {}))
      (acc ++ { used := (if everyIsGlobal env fuel (matchingSelectors env rc c) 0 (matchingSelectors env rc c).length rc ||
        isNestedInGlobalParent c rc then [c.id] else []) ++ (if env.staticMarks then staticUsed env c else []) })) ↔
    i ∈ g.of acc ∨ EntryMark S env fuel els rc c g i := by
  rw [mem_foldl g i _ (fun e => i ∈ g.of (applySelector S env fuel (matchingSelectors env rc c) rc e .bwd 0
      (matchingSelectors env rc c).length).2 ∨ ((applySelector S env fuel (matchingSelectors env rc c) rc e .bwd 0
      (matchingSelectors env rc c).length).1 = true ∧ i ∈ g.of { used := [c.id] }))]
  · rw [of_append, or_assoc]
    refine or_congr_right (or_congr ?_ Iff.rfl)
    simp only [hs, Bool.false_eq_true, ↓reduceIte, List.append_nil, Bool.or_eq_true]
    split
    · rename_i h; simp only [h, true_and]
    · rename_i h; simp only [h, false_and, iff_false]; exact of_empty g i
  · intro acc e
    simp only []
    rw [of_append, of_append, or_assoc]
    refine or_congr_right (or_congr_right ?_)
    split
    · rename_i h; simp only [h, true_and]
    · rename_i h
      simp only [h, false_and, iff_false, Bool.false_eq_true]; exact of_empty g i

/-- **The marks of PruneStyleSheet** (step 2 of sec-prunestylesheet) are the marks of the entries of the
    selector lists of the rules that it visits. -/
theorem mem_pruneItems (S : Search) (env : Env) (hs : env.staticMarks = false) (fuel : Nat) (els : List At) (g : Part) (i : Nat) :
    ∀ (items : List Item) (rc : RCtx), i ∈ g.of (pruneItems S env fuel els rc items) ↔
      ∃ sel rc', sel :: rc' ∈ ctxs rc items ∧ ∃ c ∈ sel, EntryMark S env fuel els (sel :: rc') c g i
  | [], rc => by
    simp only [pruneItems, ctxs, List.not_mem_nil, false_and, exists_const, iff_false]
    exact of_empty g i
  | .rule sel block :: is, rc => by
    rw [pruneItems, of_append, of_append, mem_pruneItems S env hs fuel els g i is rc]
    have h1 := mem_foldl g i _ (EntryMark S env fuel els (sel :: rc) · g i)
      (entry_fold S env hs fuel els (sel :: rc) g i) sel Marks.empty
    simp only [show ¬ i ∈ g.of Marks.empty from of_empty g i, false_or] at h1
    rw [h1]
    have h2 : i ∈ g.of (if isGlobalBlockRule sel = true then ({} : Marks) else pruneItems S env fuel els (sel :: rc) block) ↔
        ∃ sel' rc', sel' :: rc' ∈ (if isGlobalBlockRule sel = true then [] else ctxs (sel :: rc) block) ∧
          ∃ c ∈ sel', EntryMark S env fuel els (sel' :: rc') c g i := by
      split
      · simp only [List.not_mem_nil, false_and, exists_const, iff_false]; exact of_empty g i
      · exact mem_pruneItems S env hs fuel els g i block (sel :: rc)
    rw [h2]
    simp only [ctxs, List.cons_append, List.mem_cons, List.mem_append]
    constructor
    · rintro ((h | ⟨s, r, h, h'⟩) | ⟨s, r, h, h'⟩)
      · exact ⟨sel, rc, .inl rfl, h⟩
      · exact ⟨s, r, .inr (.inl h), h'⟩
      · exact ⟨s, r, .inr (.inr h), h'⟩
    · rintro ⟨s, r, h | h | h, h'⟩
      · simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl (.inl h')
      · exact .inl (.inr ⟨s, r, h, h'⟩)
      · exact .inr ⟨s, r, h, h'⟩
  | .at _ _ (some b) :: is, rc => by
    rw [pruneItems, of_append, mem_pruneItems S env hs fuel els g i b rc, mem_pruneItems S env hs fuel els g i is rc]
    simp only [ctxs, List.mem_append]
    constructor
    · rintro (⟨s, r, h, h'⟩ | ⟨s, r, h, h'⟩)
      · exact ⟨s, r, .inl h, h'⟩
      · exact ⟨s, r, .inr h, h'⟩
    · rintro ⟨s, r, h | h, h'⟩
      · exact .inl ⟨s, r, h, h'⟩
      · exact .inr ⟨s, r, h, h'⟩
  | .at _ _ none :: is, rc => by simp only [pruneItems, ctxs]; exact mem_pruneItems S env hs fuel els g i is rc
  | .decl _ _ :: is, rc => by simp only [pruneItems, ctxs]; exact mem_pruneItems S env hs fuel els g i is rc

/-- The fuel of `prune` (sec-prunestylesheet). -/
abbrev fuelOf (sheet : List Item) : Nat := itemsCost [] sheet

/-- The marks of `prune` for any list of marks: those of the entries, and, for the used selectors, those
    of step 1 (sec-prunestylesheet). -/
theorem mem_prune (sheet : List Item) (t : List Node) (g : Part) (i : Nat) :
    i ∈ g.of (prune sheet t) ↔ (∃ sel rc, sel :: rc ∈ ctxs [] sheet ∧ ∃ c ∈ sel,
      EntryMark (searchOf t) (envOf sheet false) (fuelOf sheet) (subjects t) (sel :: rc) c g i) ∨
      i ∈ g.of { used := stepOne (envOf sheet false) sheet } := by
  unfold prune
  rw [of_append, mem_pruneItems _ _ rfl]

/-! ## Where the marks of ApplySelector come from -/

theorem deep_mem {c : Cx} {l : List Cx} (h : c ∈ l) :
    c.id ∈ usedDeep l ∧ ∀ i ∈ usedDeep.usedRels c.rels, i ∈ usedDeep l := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    obtain ⟨j, rels⟩ := d
    rw [usedDeep]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by simp, fun i hi => List.mem_append_left _ (List.mem_cons_of_mem _ hi)⟩
    · exact ⟨List.mem_append_right _ (ih h).1, fun i hi => List.mem_append_right _ ((ih h).2 i hi)⟩

theorem rels_mem {r : Rel} {l : List Rel} (h : r ∈ l) : ∀ i ∈ usedDeep.usedSels r.sels, i ∈ usedDeep.usedRels l := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    obtain ⟨j, k, sels⟩ := d
    intro i hi
    rw [usedDeep.usedRels]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hi
    · exact List.mem_append_right _ (ih h i hi)

theorem rels_all {l : List Rel} {i : Nat} (h : i ∈ usedDeep.usedRels l) : ∃ r ∈ l, i ∈ usedDeep.usedSels r.sels := by
  induction l with
  | nil => simp [usedDeep.usedRels] at h
  | cons d l ih =>
    obtain ⟨j, k, sels⟩ := d
    rw [usedDeep.usedRels] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨r, h1, h2⟩ := ih h; exact ⟨r, List.mem_cons_of_mem _ h1, h2⟩

theorem sels_mem {s : Simple} {n : String} {a : List Cx} (hs : s = .pc n (some a)) {l : List Simple} (h : s ∈ l) :
    ∀ i ∈ usedDeep a, i ∈ usedDeep.usedSels l := by
  subst hs
  induction l with
  | nil => simp at h
  | cons d l ih =>
    intro i hi
    rcases List.mem_cons.mp h with rfl | h
    · rw [usedDeep.usedSels]; exact List.mem_append_left _ hi
    · have := ih h i hi
      cases d with
      | pc m b => cases b <;> simp only [usedDeep.usedSels, List.mem_append] <;> simp [this]
      | pe m b => cases b <;> simp only [usedDeep.usedSels, List.mem_append] <;> simp [this]
      | _ => simpa only [usedDeep.usedSels] using this

theorem sels_filter (p : Simple → Bool) (l : List Simple) {i : Nat} (h : i ∈ usedDeep.usedSels (l.filter p)) :
    i ∈ usedDeep.usedSels l := by
  induction l with
  | nil => simp [usedDeep.usedSels] at h
  | cons d l ih =>
    have cons : i ∈ usedDeep.usedSels l → i ∈ usedDeep.usedSels (d :: l) := by
      intro h'
      cases d with
      | pc m b => cases b <;> simp only [usedDeep.usedSels, List.mem_append] <;> simp [h']
      | pe m b => cases b <;> simp only [usedDeep.usedSels, List.mem_append] <;> simp [h']
      | _ => simpa only [usedDeep.usedSels] using h'
    rw [List.filter_cons] at h
    split at h
    · cases d with
      | pc m b =>
        cases b with
        | none => simp only [usedDeep.usedSels] at h ⊢; exact ih h
        | some b =>
          simp only [usedDeep.usedSels, List.mem_append] at h ⊢
          exact h.imp id ih
      | pe m b =>
        cases b with
        | none => simp only [usedDeep.usedSels] at h ⊢; exact ih h
        | some b =>
          simp only [usedDeep.usedSels, List.mem_append] at h ⊢
          exact h.imp id ih
      | _ => simp only [usedDeep.usedSels] at h ⊢; exact ih h
    · exact cons (ih h)

theorem truncate_mem {env : Env} {c : Cx} {r : Rel} (h : r ∈ truncate env c) :
    ∃ q ∈ c.rels, r.id = q.id ∧ ∀ i ∈ usedDeep.usedSels r.sels, i ∈ usedDeep.usedSels q.sels := by
  unfold truncate at h
  simp only at h
  split at h
  · simp at h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    refine ⟨q, List.mem_of_mem_take hq, ?_⟩
    split
    · exact ⟨rfl, fun i hi => sels_filter _ _ hi⟩
    · exact ⟨rfl, fun _ hi => hi⟩

theorem truncate_deep {env : Env} {c : Cx} : ∀ i ∈ usedDeep.usedRels (truncate env c), i ∈ usedDeep.usedRels c.rels := by
  intro i hi
  obtain ⟨r, hr, hi⟩ := rels_all hi
  obtain ⟨q, hq, _, h⟩ := truncate_mem hr
  exact rels_mem hq i (h i hi)

theorem comb_deep (r : Rel) (k : Option Comb) (l : List Rel) :
    usedDeep.usedRels ({ r with comb := k } :: l) = usedDeep.usedRels (r :: l) := by
  obtain ⟨_, _, _⟩ := r; simp [usedDeep.usedRels]

theorem matching_deep {env : Env} {rc : RCtx} {c : Cx} :
    ∀ i ∈ usedDeep.usedRels (matchingSelectors env rc c), i ∈ usedDeep.usedRels c.rels := by
  intro i hi
  refine truncate_deep (env := env) i ?_
  unfold matchingSelectors at hi
  simp only at hi
  split at hi
  · split at hi
    · rename_i r rs he
      rw [he]
      have : usedDeep.usedRels (nestRel :: { r with comb := r.comb.orElse fun _ => some .desc } :: rs) =
          usedDeep.usedRels ({ r with comb := r.comb.orElse fun _ => some .desc } :: rs) := by
        simp [nestRel, usedDeep.usedRels, usedDeep.usedSels]
      rw [this, comb_deep] at hi; exact hi
    · simp [usedDeep.usedRels] at hi
  · exact hi

/-- A set of elements that the searches do not leave (sec-ancestorelements, sec-descendantelements,
    sec-possibleelementsiblings). -/
structure Closed (S : Search) (E : At → Prop) : Prop where
  anc : ∀ e, E e → ∀ adj, ∀ p ∈ S.anc e.ctx adj, E p
  path : ∀ e, E e → ∀ p ∈ pathElements e.ctx, E p
  desc : ∀ e, E e → ∀ adj, ∀ p ∈ S.desc e adj, E p
  sib : ∀ e, E e → ∀ d adj p, some p ∈ S.sib d adj e.ctx → E p

/-- The marks are only on elements of `E` and on complex selectors of `U`
    (sec-css-scoped-elements). -/
def Within (U : Nat → Prop) (E : At → Prop) (k : Marks) : Prop := (∀ i ∈ k.used, U i) ∧ ∀ i ∈ k.els, ∃ e, E e ∧ e.id = i

theorem within_append {U : Nat → Prop} {E : At → Prop} {a b : Marks} (h1 : Within U E a) (h2 : Within U E b) :
    Within U E (a ++ b) :=
  ⟨fun i hi => (List.mem_append.mp hi).elim (h1.1 i) (h2.1 i), fun i hi => (List.mem_append.mp hi).elim (h1.2 i) (h2.2 i)⟩

theorem within_empty {U : Nat → Prop} {E : At → Prop} : Within U E {} := ⟨by simp, by simp⟩

theorem within_folded {U : Nat → Prop} {E : At → Prop} {rs : List (Bool × Marks)} (h : ∀ x ∈ rs, Within U E x.2) :
    Within U E (rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨x, hx, hi⟩ := (mem_folded .used i rs).mp hi; exact (h x hx).1 i hi
  · obtain ⟨x, hx, hi⟩ := (mem_folded .els i rs).mp hi; exact (h x hx).2 i hi

theorem within_used {U : Nat → Prop} {E : At → Prop} {i : Nat} (h : U i) (r : List Nat) :
    Within U E { used := [i], rels := r } := ⟨by simpa using h, by simp⟩

theorem within_ite {U : Nat → Prop} {E : At → Prop} {b : Prop} [Decidable b] {k : Marks} (h : b → Within U E k) :
    Within U E (if b then k else {}) := by
  split
  · exact h ‹_›
  · exact within_empty

theorem within_ite2 {U : Nat → Prop} {E : At → Prop} {b : Prop} [Decidable b] {x : Bool × Marks} (h : Within U E x.2) :
    Within U E (if b then x else (false, {})).2 := by
  split
  · exact h
  · exact within_empty

/-- **Where the marks come from** (sec-applyselector, sec-applycombinator,
    sec-relativeselectormightapply): evaluating a selector at an element of a set that the searches do not
    leave marks only elements of the set, and only complex selectors in the arguments of the selector
    (`usedRels`) or in the selector lists of the parent rules (`rc.tail`). -/
theorem apply_from (S : Search) (env : Env) (U : Nat → Prop) (E : At → Prop) (hE : Closed S E) : ∀ fuel : Nat,
    (∀ sels rc e dir frm to, (∀ i ∈ usedDeep.usedRels sels, U i) → (∀ l ∈ rc.tail, ∀ i ∈ usedDeep l, U i) → E e →
      Within U E (applySelector S env fuel sels rc e dir frm to).2) ∧
    (∀ r sels frm to rc e dir, (∀ i ∈ usedDeep.usedRels sels, U i) → (∀ l ∈ rc.tail, ∀ i ∈ usedDeep l, U i) → E e →
      Within U E (applyCombinator S env fuel r sels frm to rc e dir).2) ∧
    (∀ r rc e dir, (∀ i ∈ usedDeep.usedSels r.sels, U i) → (∀ l ∈ rc.tail, ∀ i ∈ usedDeep l, U i) → E e →
      Within U E (mightApply S env fuel r rc e dir).2) ∧
    (∀ r rc e dir ss, (∀ i ∈ usedDeep.usedSels r.sels, U i) → (∀ s ∈ ss, s ∈ r.sels) → (∀ l ∈ rc.tail, ∀ i ∈ usedDeep l, U i) →
      E e → Within U E (simplesApply S env fuel r rc e dir ss).2) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | exact within_empty | (rename_i ss _ _ _ _; cases ss <;> exact within_empty)
  | succ fuel ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sels rc e dir frm to hU hr he
      rw [applySelector.eq_def]
      by_cases hle : to ≤ frm
      · simp only [hle, ↓reduceIte]; exact within_empty
      · simp only [hle, ↓reduceIte]
        have at_ : ∀ k : Nat, ∀ i ∈ usedDeep.usedSels (sels[k]?.getD univRel).sels, U i := by
          intro k i hi
          cases hg : sels[k]? with
          | none => rw [hg] at hi; simp [univRel, usedDeep.usedSels] at hi
          | some r => rw [hg] at hi; exact hU i (rels_mem (List.mem_of_getElem? hg) i hi)
        refine within_append (within_append (h3 _ _ _ _ (at_ _) hr he) (within_ite2 (h2 _ _ _ _ _ _ _ hU hr he))) (within_ite fun _ => ?_)
        exact ⟨by simp, fun i hi => ⟨e, he, (List.mem_singleton.mp hi).symm⟩⟩
    · intro r sels frm to rc e dir hU hr he
      rw [applyCombinator.eq_def]
      simp only
      split
      · exact within_empty
      · refine within_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        refine h1 _ _ _ _ _ _ hU hr ?_
        cases dir
        · exact hE.desc e he _ p hp
        · exact hE.anc e he _ p hp
      · refine within_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases dir
        · exact h1 _ _ _ _ _ _ hU hr (hE.desc e he _ p hp)
        · exact h1 _ _ _ _ _ _ hU hr (hE.anc e he _ p hp)
      · refine within_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases p with
        | none => exact within_empty
        | some p => exact h1 _ _ _ _ _ _ hU hr (hE.sib e he _ _ p hp)
      · refine within_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases p with
        | none => exact within_empty
        | some p => exact h1 _ _ _ _ _ _ hU hr (hE.sib e he _ _ p hp)
      · exact within_empty
    · intro r rc e dir hU hr he
      rw [mightApply]
      exact h4 r rc e dir r.sels hU (fun _ h => h) hr he
    · intro r rc e dir ss hU hs hr he
      cases ss with
      | nil => exact within_empty
      | cons s ss =>
        have cont : ∀ k : Marks, Within U E k → Within U E (k ++ (simplesApply S env fuel r rc e dir ss).2) :=
          fun k hk => within_append hk (h4 r rc e dir ss hU (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hr he)
        have cont0 := cont {} within_empty
        have key : ∀ rs : List (Bool × Marks), (∀ x ∈ rs, Within U E x.2) →
            Within U E (if rs.any (·.1) = true then
              ((simplesApply S env fuel r rc e dir ss).1,
                rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty ++ (simplesApply S env fuel r rc e dir ss).2)
              else (false, rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty)).2 := by
          intro rs hrs
          split
          · exact cont _ (within_folded hrs)
          · exact within_folded hrs
        have args : ∀ n a, s = .pc n (some a) → ∀ c ∈ a, U c.id ∧ ∀ i ∈ usedDeep.usedRels c.rels, U i := by
          intro n a hsa c hc
          have := sels_mem hsa (hs s List.mem_cons_self)
          exact ⟨hU _ (this _ (deep_mem hc).1), fun i hi => hU _ (this _ ((deep_mem hc).2 i hi))⟩
        unfold simplesApply
        simp only
        split
        · -- :has(...)
          rename_i a
          refine key _ fun x hx => ?_
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          obtain ⟨u1, u2⟩ := args _ _ rfl c hc
          split
          · exact within_used u1 _
          · rename_i first rest ht
            have hd : ∀ i ∈ usedDeep.usedRels (first :: rest), U i := fun i hi => u2 i (truncate_deep (env := env) i (by rw [ht]; exact hi))
            refine within_append (within_append (within_ite2 (h1 _ _ _ _ _ _ (by rw [comb_deep]; exact hd) hr he))
              (h1 _ _ _ _ _ _ ?_ hr he)) (within_ite fun _ => within_used u1 _)
            · intro i hi
              have : usedDeep.usedRels (univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest) =
                  usedDeep.usedRels ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := by
                simp [univRel, usedDeep.usedRels, usedDeep.usedSels]
              rw [this, comb_deep] at hi; exact hd i hi
        · exact cont0
        · exact cont0
        · exact cont0
        · exact cont0
        · -- the other pseudo-classes
          rename_i n b _
          split
          · exact within_empty
          split
          · split
            · exact within_empty
            · rename_i a
              split
              · split
                · rename_i c _
                  exact h1 _ _ _ _ _ _ (args _ _ rfl c List.mem_cons_self).2 hr he
                · exact within_empty
              · exact cont0
          split
          · split
            · exact cont0
            · rename_i a
              have fold : ∀ (l : List Cx) (k : Marks), Within U E k →
                  Within U E (l.foldl (fun acc c => acc ++ (if c.rels.length > 1 then
                    ({ rels := (truncate env c).map (·.id), els := (e :: pathElements e.ctx).map At.id } : Marks) else {})) k) := by
                intro l
                induction l with
                | nil => exact fun _ h => h
                | cons c l ih =>
                  intro k hk
                  refine ih _ (within_append hk (within_ite fun _ => ⟨by simp, fun i hi => ?_⟩))
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact ⟨_, he, rfl⟩
                  · exact ⟨p, hE.path e he p hp, rfl⟩
              refine cont _ (fold _ _ ⟨fun i hi => ?_, by simp⟩)
              exact hU i (sels_mem rfl (hs _ List.mem_cons_self) i hi)
          split
          · split
            · exact cont0
            · rename_i a
              refine key _ fun x hx => ?_
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
              obtain ⟨u1, u2⟩ := args _ _ rfl c hc
              have hk := h1 (truncate env c) rc e .bwd 0 (truncate env c).length (fun i hi => u2 i (truncate_deep i hi)) hr he
              split
              · exact within_used u1 _
              · split
                · exact within_append hk (within_used u1 _)
                · split
                  · exact within_append hk (within_used u1 _)
                  · exact hk
          · exact cont0
        · split
          · exact cont0
          · split
            · exact cont0
            · exact within_empty
        · split
          · exact cont0
          · exact within_empty
        · split
          · exact cont0
          · exact within_empty
        · split
          · exact cont0
          · exact within_empty
        · split
          · rename_i parent prc
            refine key _ fun x hx => ?_
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            have hp := hr parent (by simp)
            refine within_append (h1 _ _ _ _ _ _ (fun i hi => hp i ((deep_mem hc).2 i (matching_deep i hi)))
              (fun l hl => hr l (by simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl)) he)
              (within_ite fun _ => within_used (hp _ (deep_mem hc).1) _)
          · exact cont0

end SvelteStyle.Pkg17Styling06
