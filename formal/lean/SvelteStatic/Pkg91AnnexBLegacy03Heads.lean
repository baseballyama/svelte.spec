/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: "reassigned" in the sense of Annex B
  (sec-annex-b-legacy), for legacy.reactive.module-dependency.

  In Annex B a binding is reassigned by an assignment expression, an update expression or a `bind:`
  directive. `Ctx.reassigned` also counts the head of a `for`-`in` or `for`-`of` statement, which is
  no assignment expression. This module separates the two on the syntax trees:

  * `HeadIn b e i`: `i` is an identifier that the head of a `for`-`in` or `for`-`of` statement in
    `e`, at any depth, assigns;
  * `analyze_head`: the analysis marks exactly these references as those of a head;
  * `reassignedByExpr` and `reassignedByExpr_iff`: the function that the check of this package uses,
    and its meaning on the trees.
-/
import SvelteStatic.Pkg01SourceText03Targets

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg03Scoping01 (Stands parts calls calls_parts mem_walk parts_lt isDecl mem_walkList
  withModuleSnippets groupFor_analysed)
open SvelteStatic.Pkg05DerivedEffects01 (boundIds boundIdsL)
open SvelteStatic.Pkg01SourceText03 (written Assigning calls_assigning mem_boundIdsL TreesOk Analysed
  Writes BoundIn analyze_written nodup_map_inj nameRefs_read)

/-! ## The heads of `for` statements -/

/-- The identifiers that a node by itself assigns as the head of a `for`-`in` or `for`-`of` statement
    (ECMA-262 ForIn/OfStatement). -/
def headTargets : Es → List (String × Span)
  | .forInOf _ l _ _ _ => boundIds l
  | _ => []

/-- `i` is assigned by the head of a `for`-`in` or `for`-`of` statement that stands in `e`, at any
    depth (state.decl.for-head). -/
def HeadIn (b : Bool) (e : Es) (i : String × Span) : Prop :=
  ∃ e', Stands b e false e' ∧ i ∈ headTargets e'

/-- The identifiers of a node that is walked as the head of a `for` statement or as a part of it. -/
def headMode : Es.Mode → Es → List (String × Span)
  | .assign _ true _, e => boundIds e
  | _, _ => []

/-- The analysis has a reference `i` that a head assigns. -/
def HeadRef (A : List Item) (i : String × Span) : Prop :=
  ∃ r c u p, Item.ref i.1 i.2 r c true u p ∈ A ∧ written r = true

set_option maxHeartbeats 2000000 in
/-- The heads of a node are those of the modes of its parts. -/
theorem step_head (m : Es.Mode) (c : Es.Ctx) (e : Es) (i : String × Span)
    (h1 : ∀ n s, e ≠ .ident n s) :
    (i ∈ headMode m e ∨ (isDecl m = false ∧ i ∈ headTargets e)) ↔
      ∃ x ∈ calls m c e, i ∈ headMode x.1 x.2.2 := by
  cases e with
  | ident n s => exact absurd rfl (h1 n s)
  | varDecl k ds sp =>
    constructor
    · cases m with
      | assign r h p => cases h <;> simp [headMode, headTargets, boundIds]
      | _ => simp [headMode, headTargets]
    · rintro ⟨x, hx, h⟩
      cases m <;> simp only [calls, isDecl, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil,
          List.mem_flatMap] at hx <;>
        (obtain ⟨d, _, hx⟩ := hx
         split at hx <;>
          simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx <;>
          first
          | (subst hx; cases h)
          | (rcases hx with rfl | ⟨_, _, rfl⟩ <;> cases h))
  | assign op t v sp =>
    by_cases h : (op == "=") = true <;>
    cases m with
    | assign r hd p => cases hd <;> simp [calls, isDecl, h, headMode, headTargets, boundIds]
    | _ => simp [calls, isDecl, h, headMode, headTargets]
  | _ =>
    cases m with
    | assign r hd p =>
      cases hd <;> simp [calls, isDecl, headMode, headTargets, boundIds, mem_boundIdsL,
        Es.Mode.base] <;> grind [headMode]
    | _ =>
      simp [calls, isDecl, headMode, headTargets, Es.Mode.base] <;>
        grind [headMode]

theorem head_step {b : Bool} {e : Es} {i : String × Span} :
    HeadIn b e i ↔ (b = false ∧ i ∈ headTargets e) ∨ ∃ x ∈ parts b e, HeadIn x.1 x.2 i := by
  constructor
  · rintro ⟨e', h, hi⟩
    cases h with
    | refl => exact .inl ⟨rfl, hi⟩
    | step hp h => exact .inr ⟨_, hp, e', h, hi⟩
  · rintro (⟨rfl, hi⟩ | ⟨x, hp, e', h, hi⟩)
    · exact ⟨e, .refl _ _, hi⟩
    · exact ⟨e', .step hp h, hi⟩

/-- The analysis marks a reference that assigns as that of a head if and only if the mode does or the
    head of a `for` statement in the node assigns it. -/
theorem walk_head (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) (i : String × Span), Assigning m →
    (HeadRef (walk m c e) i ↔ i ∈ headMode m e ∨ HeadIn (isDecl m) e i) := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c i hm
    by_cases hid : ∃ n s, e = .ident n s
    · obtain ⟨n, s, rfl⟩ := hid
      have hw : ¬ HeadIn (isDecl m) (.ident n s) i := by
        rw [head_step]
        rintro (⟨_, h⟩ | ⟨x, h, _⟩)
        · cases h
        · cases hd : isDecl m <;> rw [hd] at h <;> cases h
      constructor
      · rintro ⟨r, c', u, p, hx, hr⟩
        cases m <;> simp only [walk, List.mem_singleton] at hx <;> cases hx
        exact .inl (by simp [headMode, boundIds])
      · rintro (h | h)
        · cases m with
          | assign r hd p =>
            cases hd with
            | false => cases h
            | true =>
              have h : i = (n, s) := by simpa [headMode, boundIds] using h
              subst h
              exact ⟨r, c, false, p, by simp [walk], by rw [show r = .assign from hm]; rfl⟩
          | _ => cases h
        · exact absurd h hw
    · have hne : ∀ n s, e ≠ .ident n s := fun n s h => hid ⟨n, s, h⟩
      have h1 : HeadRef (walk m c e) i ↔ ∃ x ∈ calls m c e, HeadRef (walk x.1 x.2.1 x.2.2) i := by
        constructor
        · rintro ⟨r, c', u, p, hx, hr⟩
          rcases (mem_walk m c e _).2 hx with ho | ⟨x, hc, hx⟩
          · have := ho.1 _ _ _ _ _ _ _ rfl
            exfalso
            cases e with
            | ident n s => exact hne n s rfl
            | exportNamed ls sp =>
              cases m <;> simp only [walk, List.not_mem_nil, List.mem_flatMap] at hx <;>
                (obtain ⟨y, _, hy⟩ := hx
                 split at hy
                 · cases List.mem_singleton.mp hy; cases hr
                 · cases hy)
            | _ => cases hd : isDecl m <;> rw [hd] at this <;> cases this
          · exact ⟨x, hc, r, c', u, p, hx, hr⟩
        · rintro ⟨x, hc, r, c', u, p, hx, hr⟩
          exact ⟨r, c', u, p, (mem_walk m c e _).1 ⟨x, hc, hx⟩, hr⟩
      rw [h1, head_step, ← or_assoc, step_head m c e i hne, ← calls_parts m c e]
      constructor
      · rintro ⟨x, hx, h⟩
        have hp : (isDecl x.1, x.2.2) ∈ parts (isDecl m) e := by
          rw [← calls_parts m c]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        rcases (ih x.2.2 (parts_lt hp) x.1 x.2.1 i (calls_assigning hm x hx)).mp h with h | h
        · exact .inl ⟨x, hx, h⟩
        · exact .inr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩
      · intro h
        have : ∃ x ∈ calls m c e, i ∈ headMode x.1 x.2.2 ∨ HeadIn (isDecl x.1) x.2.2 i := by
          rcases h with ⟨x, hx, h⟩ | ⟨_, hy, h⟩
          · exact ⟨x, hx, .inl h⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact ⟨x, hx, .inr h⟩
        obtain ⟨x, hx, h⟩ := this
        have hp : (isDecl x.1, x.2.2) ∈ parts (isDecl m) e := by
          rw [← calls_parts m c]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        exact ⟨x, hx, (ih x.2.2 (parts_lt hp) x.1 x.2.1 i (calls_assigning hm x hx)).mpr h⟩

/-- **The references that the analysis marks as heads** (state.decl.for-head) are the identifiers in
    the heads of the `for`-`in` and `for`-`of` statements of the trees. -/
theorem analyze_head (roots : List Es) (i : String × Span) :
    HeadRef (analyze roots) i ↔ ∃ r ∈ roots, HeadIn false r i := by
  have h : HeadRef (analyze roots) i ↔ ∃ r ∈ roots, HeadRef (walk .expr Es.Ctx.root r) i := by
    simp only [HeadRef, analyze, mem_walkList]
    constructor
    · rintro ⟨r, c, u, p, ⟨e, he, hx⟩, hr⟩; exact ⟨e, he, r, c, u, p, hx, hr⟩
    · rintro ⟨e, he, r, c, u, p, hx, hr⟩; exact ⟨r, c, u, p, ⟨e, he, hx⟩, hr⟩
  rw [h]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [walk_head r .expr Es.Ctx.root i trivial]
  exact ⟨fun h => h.elim (fun h => by cases h) id, .inr⟩

/-! ## Reassigned in the sense of Annex B -/

/-- The places of the identifiers in the heads of the `for`-`in` and `for`-`of` statements of the
    component (state.decl.for-head). -/
def headSpans (gs : List PlacedGroup) : List Span :=
  gs.flatMap (fun g => ((refs (analyze g.roots)).filter (fun r => r.head && written r.role)).map (·.sp))

/-- `sp` is the place of an identifier that the head of a `for`-`in` or `for`-`of` statement of the
    component assigns. -/
def HeadTarget (gs : List PlacedGroup) (sp : Span) : Prop :=
  ∃ g ∈ gs, ∃ r ∈ g.roots, ∃ n, HeadIn false r (n, sp)

theorem mem_headSpans (gs : List PlacedGroup) (sp : Span) :
    sp ∈ headSpans gs ↔ HeadTarget gs sp := by
  unfold headSpans HeadTarget
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, ⟨hx, hh⟩, rfl⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨r, hr, h⟩ := (analyze_head g.roots (x.name, x.sp)).mp
      ⟨x.role, x.ctx, x.updateRoot, x.pat, by rw [← hh.1]; exact Pkg03Scoping01.mem_refs.mp hx, hh.2⟩
    exact ⟨r, hr, _, h⟩
  · rintro ⟨r, hr, n, h⟩
    obtain ⟨r', c, u, p, hm, hw⟩ := (analyze_head g.roots (n, sp)).mpr ⟨r, hr, h⟩
    exact ⟨⟨n, sp, r', c, true, u, p⟩, ⟨Pkg03Scoping01.mem_refs.mpr hm, by simp [hw]⟩, rfl⟩

/-- Whether a binding is reassigned in the sense of Annex B (sec-annex-b-legacy): by an assignment
    expression, an update expression or a `bind:` directive; `heads` are the places of the
    identifiers that only the head of a `for` statement assigns. -/
def reassignedByExpr (x : Ctx) (heads : List Span) (b : Binding) : Bool :=
  x.refs.any (fun r => written r.ref.role && !heads.any (fun s => decide (s = r.ref.span)) &&
    r.binding.any (sameBinding b)) ||
  x.binds.any (fun bo => match x.bindTarget bo.d with
    | .ident n _ => (resolve bo.env n).any (sameBinding b)
    | _ => false)

/-- **An assignment or update expression of the program assigns the binding `b`** (sec-annex-b-legacy,
    "reassigned"): in a statement of either script or in a fragment of the template, a node at any
    depth assigns an identifier `n` (`Writes`), not as the head of a `for`-`in` or `for`-`of`
    statement; no declaration inside the fragment declares `n` for it, and it resolves to `b` in the
    scope of the fragment (sec-resolvebinding). -/
def AssignedByExpr (u : UInput) (c : Component) (b : Binding) : Prop :=
  ∃ f ∈ fragOccs (uSt u.groups u.syntax u.static) c, ∃ g, Analysed u f g ∧
    ∃ r ∈ g.roots, ∃ n sp, Writes false r (n, sp) ∧ ¬HeadTarget u.groups sp ∧
      within f.js.span sp = true ∧
      (∃ x ∈ refs (analyze g.roots), x.name = n ∧ x.sp = sp ∧
        isFreeIn (decls (analyze g.roots)) f.js.span x = true) ∧
      ∃ b', resolve (withModuleSnippets (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) c f).env n = some b' ∧ sameBinding b b' = true

/-- **`reassignedByExpr` on the syntax trees** (legacy.reactive.module-dependency,
    sec-annex-b-legacy): it holds exactly for a binding that an assignment or update expression of the
    program assigns (`AssignedByExpr`) or a `bind:` directive binds (`BoundIn`). -/
theorem reassignedByExpr_iff (u : UInput) (c : Component) (ht : TreesOk u c) (b : Binding) :
    reassignedByExpr (u.ctx c) (headSpans u.groups) b = true ↔
      AssignedByExpr u c b ∨ BoundIn u c b := by
  obtain ⟨hcov, hdis⟩ := ht
  have hheads : ∀ sp, ((!(headSpans u.groups).any (fun s => decide (s = sp))) = true) ↔
      ¬HeadTarget u.groups sp := by
    intro sp
    rw [← mem_headSpans, Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro h hm; exact h sp hm (by simp)
    · intro h s hs he; exact h (of_decide_eq_true he ▸ hs)
  have hbind : (u.ctx c).binds.any (fun bo => match (u.ctx c).bindTarget bo.d with
      | .ident n _ => (resolve bo.env n).any (sameBinding b)
      | _ => false) = true ↔ BoundIn u c b := by
    rw [List.any_eq_true]
    refine exists_congr fun d => and_congr_right fun _ => ?_
    constructor
    · intro h
      split at h
      · rename_i n sp ht
        obtain ⟨b', h1, h2⟩ := (Option.any_eq_true _ _).mp h
        exact ⟨n, sp, b', ht, h1, h2⟩
      · cases h
    · rintro ⟨n, sp, b', ht, h1, h2⟩
      rw [ht]
      exact (Option.any_eq_true _ _).mpr ⟨b', h1, h2⟩
  unfold reassignedByExpr
  rw [Bool.or_eq_true, hbind]
  refine or_congr ?_ Iff.rfl
  rw [List.any_eq_true]
  have hrefs : (u.ctx c).refs = refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c :=
    rfl
  rw [hrefs]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, hheads] at h
    obtain ⟨⟨hrole, hnh⟩, h⟩ := h
    obtain ⟨b', hb, hs⟩ := (Option.any_eq_true _ _).mp h
    unfold refOccs at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨jr, hj, rfl⟩ := List.mem_map.mp hr
      have hjs : (withModuleSnippets (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          c f).js = f.js := by unfold withModuleSnippets; split <;> rfl
      have hj : jr ∈ (uSyn u.groups u.syntax).references (withModuleSnippets
        (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c f).js := hj
      rw [hjs] at hj
      rcases hcov f hf with h0 | ⟨g, e, A, he, hg⟩
      · rw [h0] at hj; cases hj
      · have hj : jr ∈ fragReferences A f.js.span := by
          have := derived_references (an := analysed (toGroups u.groups)) he hg
          rw [← this]; exact hj
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hx, hx2⟩ := List.mem_filter.mp hx
        rw [Bool.and_eq_true] at hx2
        rw [(groupFor_analysed hg).2] at hx hx2
        obtain ⟨r, hr, hw⟩ := (analyze_written g.roots (x.name, x.sp)).mp ⟨x, hx, hrole, rfl, rfl⟩
        exact ⟨f, hf, g, ⟨e, A, he, hg⟩, r, hr, x.name, x.sp, hw, hnh, hx2.1,
          ⟨x, hx, rfl, rfl, hx2.2⟩, b', hb, hs⟩
    · obtain ⟨v, _, hr⟩ := List.mem_flatMap.mp hr
      rw [nameRefs_read hr] at hrole; cases hrole
  · rintro ⟨f, hf, g, ⟨e, A, he, hg⟩, r, hr, n, sp, hw, hnh, hin, ⟨x, hx, rfl, rfl, hfree⟩, b', hb, hs⟩
    obtain ⟨y, hy, hrole, h1, h2⟩ := (analyze_written g.roots (x.name, x.sp)).mpr ⟨r, hr, hw⟩
    obtain rfl : y = x := nodup_map_inj (hdis g (groupFor_analysed hg).1) y hy x hx
      (by dsimp only at h2 ⊢; rw [h2])
    refine ⟨⟨⟨y.name, y.sp, y.role, (fnsIn f.js.span y.ctx).length,
      (enclIn f.js.span y.ctx).any (fun x => !x.arrow)⟩, withModuleSnippets (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) c f⟩, ?_, ?_⟩
    · unfold refOccs
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ?_⟩)
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      have hjs : (withModuleSnippets (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          c f).js = f.js := by unfold withModuleSnippets; split <;> rfl
      show _ ∈ (uSyn u.groups u.syntax).references (withModuleSnippets
        (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c f).js
      rw [hjs]
      have := derived_references (an := analysed (toGroups u.groups)) he hg
      rw [show (uSyn u.groups u.syntax).references f.js = _ from this, (groupFor_analysed hg).2]
      exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hx, by simp [hin, hfree]⟩, rfl⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, hheads]
      exact ⟨⟨hrole, hnh⟩, (Option.any_eq_true _ _).mpr ⟨b', hb, hs⟩⟩

/-- **The head of a `for` statement alone reassigns nothing in the sense of Annex B**
    (sec-annex-b-legacy): `for (a of l) s` assigns `a` only as a head. -/
theorem head_only (isAwait : Bool) (n : String) (s sp : Span) (gs : List PlacedGroup)
    (p : PlacedGroup) (hp : p ∈ gs) (r body : Es)
    (h : Es.forInOf isAwait (.ident n s) r body sp ∈ p.roots) : HeadTarget gs s :=
  ⟨p, hp, _, h, n, _, .refl _ _, by simp [headTargets, boundIds]⟩

end SvelteStatic.Pkg91AnnexBLegacy03
