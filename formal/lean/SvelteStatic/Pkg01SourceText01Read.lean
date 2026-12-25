/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: the answers that the unified check reads
  about a JavaScript fragment (`uSyn`, `uSt`), stated on the syntax trees of the fragment.

  * `groupAt` is the group of syntax trees that describes a fragment and `treesAt` the trees of the
    fragment; `readOk` is the condition that they describe it, and `Ready` that this holds for the
    whole component. Both are decidable, and `check-mode` evaluates them on every input.
  * `topLevelAwait_iff` (sec-containstoplevelawait) and `references_iff`, `classNames_iff`
    (sec-freerunereference): the answers of the derived oracle are the relations `AwaitIn` and
    `FreeIn` of the trees.
  * `strip_answers`: rewriting the trees (`Strip`) does not change them.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.Pkg01SourceText01

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## The trees of a fragment -/

/-- The group of syntax trees that describes the fragment with span `s` (sec-annex-d-static-es):
    the first one that covers it. -/
def groupAt (gs : List PlacedGroup) (s : Span) : Option PlacedGroup :=
  gs.find? (fun g => covers g.span s)

/-- The syntax trees of the fragment `f`: the roots of its group that lie in it (for a script, its
    statements; for a statement of a script, that statement). -/
def treesAt (gs : List PlacedGroup) (f : Js) : List Es :=
  match groupAt gs f.span with
  | some g => g.roots.filter (fun r => within f.span r.span)
  | none => []

/-- Whether two spans have no code point in common (sec-annex-d-core). -/
def apart (a b : Span) : Bool := decide (b.stop ≤ a.start) || decide (a.stop ≤ b.start)

/-- The trees describe the fragment `f`: its group is in the table, and each root of the group is
    in the fragment or apart from it; or no group covers the fragment, its text has no letter and
    no digit (an empty parameter list), and the tables record nothing in it. -/
def readOk (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (f : Js) : Bool :=
  match groupAt gs f.span with
  | some g => (t.fragment? f).isSome &&
      g.roots.all (fun r => within f.span r.span || apart f.span r.span)
  | none => f.text.toList.all (fun c => !c.isAlphanum) && ((uSyn gs t).references f).isEmpty &&
      !(uSyn gs t).topLevelAwait f && ((uSt gs t s).classNames f).isEmpty

/-- The fragments that mode determination reads: the instance script as a whole
    (sec-determinecomponentmode step 5) and every fragment of the component (steps 6 and 7). -/
def modeFragments (st : JsStatic) (c : Component) : List Js :=
  (instanceScript c).toList.map (·.content) ++ (fragOccs st c).map (·.js)

/-- Whether the inputs of mode determination fit together: every syntax tree is `legal`, and the
    trees describe every fragment that is read. `check-mode` evaluates it. -/
def modeInputOk (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (c : Component) : Bool :=
  gs.all (fun g => g.roots.all (legal true .eval)) &&
    (modeFragments (uSt gs t s) c).all (readOk gs t s)

/-- The inputs of mode determination fit together (`modeInputOk`): the hypothesis of the theorems
    about syntax trees. -/
def Ready (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (c : Component) : Prop :=
  modeInputOk gs t s c = true

theorem Ready.legal {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) : ∀ g ∈ gs, ∀ r ∈ g.roots, legal true .eval r = true := by
  unfold Ready modeInputOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1

theorem Ready.frag {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) {f : FragOcc} (hf : f ∈ fragOccs (uSt gs t s) c) :
    readOk gs t s f.js = true := by
  unfold Ready modeInputOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩))

theorem Ready.script {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) {sc : Script} (hs : instanceScript c = some sc) :
    readOk gs t s sc.content = true := by
  unfold Ready modeInputOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ (List.mem_append_left _ (by simp [hs]))

/-! ## The derived oracle, fragment by fragment -/

theorem groupFor_eq (gs : List PlacedGroup) (s : Span) :
    groupFor (analysed (toGroups gs)) s =
      (groupAt gs s).map (fun g => (⟨g.roots, g.span⟩, analyze g.roots)) := by
  unfold groupFor analysed toGroups groupAt
  rw [List.map_map, List.find?_map]
  rfl

/-- The entry of the derived table for an entry of the table. -/
def derivedEntry (gs : List PlacedGroup) (e : FragmentEntry) : FragmentEntry :=
  match groupAt gs e.span with
  | some g => fragmentEntry (analyze g.roots) e
  | none => e

theorem derived_fragment? (gs : List PlacedGroup) (t : SyntaxTable) (f : Js) :
    (deriveSyntax (analysed (toGroups gs)) t).fragment? f = (t.fragment? f).map (derivedEntry gs) := by
  have h : (deriveSyntax (analysed (toGroups gs)) t).fragments =
      t.fragments.map (derivedEntry gs) := by
    unfold deriveSyntax
    dsimp only
    apply List.map_congr_left
    intro e _
    rw [groupFor_eq]
    unfold derivedEntry
    cases groupAt gs e.span <;> rfl
  unfold SyntaxTable.fragment?
  rw [h, find?_map_keep _ _ (fun x => by unfold derivedEntry; split <;> rfl)]

theorem uSyn_references (gs : List PlacedGroup) (t : SyntaxTable) (f : Js) :
    (uSyn gs t).references f =
      ((t.fragment? f).map (derivedEntry gs)).elim [] (·.references) := by
  unfold uSyn SyntaxTable.toJsSyntax
  simp only [derived_fragment?]

theorem uSyn_topLevelAwait (gs : List PlacedGroup) (t : SyntaxTable) (f : Js) :
    (uSyn gs t).topLevelAwait f =
      ((t.fragment? f).map (derivedEntry gs)).elim false (·.topLevelAwait) := by
  unfold uSyn SyntaxTable.toJsSyntax
  simp only [derived_fragment?]

theorem uSyn_shape (gs : List PlacedGroup) (t : SyntaxTable) :
    (uSyn gs t).shape = t.toJsSyntax.shape := by
  funext f
  unfold uSyn SyntaxTable.toJsSyntax
  simp only [derived_fragment?]
  cases t.fragment? f with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.elim]
    unfold derivedEntry
    split <;> rfl

/-- The class names of the derived table (sec-annex-d-static-es). -/
def classTable (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) : List BoundEntry :=
  s.classNames.filter (fun e => !(groupAt gs e.span).isSome) ++
    t.fragments.filterMap (fun e => (groupAt gs e.span).bind (fun g =>
      let ns := fragClassNames (analyze g.roots) e.span
      if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩))

theorem uSt_classNames (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (f : Js) :
    (uSt gs t s).classNames f = ((classTable gs t s).find?
      (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.names) := by
  have h : (deriveStatic (analysed (toGroups gs)) t s).classNames = classTable gs t s := by
    unfold deriveStatic classTable
    simp only [groupFor_eq, Option.isSome_map, Option.map_map]
    congr 1
    rw [List.filterMap_filterMap, List.filterMap_filter]
    congr 1
    funext e
    cases groupAt gs e.span with
    | none => rfl
    | some g => rfl
  unfold uSt StaticTable.toJsStatic
  simp only [h]

theorem classNames_covered {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    {g : PlacedGroup} (hg : groupAt gs f.span = some g) (ht : (t.fragment? f).isSome = true) :
    (uSt gs t s).classNames f = fragClassNames (analyze g.roots) f.span := by
  rw [uSt_classNames]
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨hm0, hk0, hs0⟩ := fragment?_some he0
  cases hf : (classTable gs t s).find? (fun e => e.kind == f.kind && e.span == f.span) with
  | some b =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true] at hp
    have hs := span_eq_of_beq hp.2
    unfold classTable at hm
    rcases List.mem_append.mp hm with hm | hm
    · have := (List.mem_filter.mp hm).2
      rw [hs, hg] at this
      simp at this
    · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hm
      cases hge : groupAt gs e.span with
      | none => rw [hge] at he; cases he
      | some g' =>
        rw [hge] at he
        simp only [Option.bind_some] at he
        split at he
        · cases he
        · cases he
          simp only at hs
          rw [hs, hg] at hge
          cases hge
          simp [hs]
  | none =>
    simp only [Option.elim]
    cases hn : (fragClassNames (analyze g.roots) f.span) with
    | nil => rfl
    | cons a l =>
      exfalso
      rw [List.find?_eq_none] at hf
      refine hf ⟨e0.kind, e0.span, fragClassNames (analyze g.roots) e0.span⟩ ?_ ?_
      · refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨e0, hm0, ?_⟩)
        rw [hs0, hg]
        simp [hn]
      · simp [hk0, hs0]

/-! ## Resolution inside a fragment -/

/-- `FreeIn gs f cls n` (sec-freerunereference steps 1 and 3, the scopes that the trees create):
    in a syntax tree of the fragment `f`, the name `n` occurs in an evaluated position, and no
    declaration of `n` is in a scope of the trees that encloses the occurrence. The declarations
    of `n` at the top level of a script are in the scope of the component, not of the trees.
    `cls` tells the name of a class expression from an identifier. -/
def FreeIn (gs : List PlacedGroup) (f : Js) (cls : Bool) (n : String) : Prop :=
  ∃ g, groupAt gs f.span = some g ∧ ∃ r ∈ g.roots, within f.span r.span = true ∧
    ∃ it ∈ walk .expr Es.Ctx.root r, ∃ sp c, occOf it = some (cls, n, sp, c) ∧
      ∀ d ∈ decls (analyze g.roots), d.name = n → d.scope ∈ c.chain → d.scope.tag = .outer

theorem mem_analyze {it : Item} {roots : List Es} :
    it ∈ analyze roots ↔ ∃ r ∈ roots, it ∈ walk .expr Es.Ctx.root r := by
  unfold analyze
  rw [mem_walkList]
  constructor
  · rintro ⟨v, hv, hi⟩
    simp only [visits, List.mem_map] at hv
    obtain ⟨r, hr, rfl⟩ := hv
    exact ⟨r, hr, hi⟩
  · rintro ⟨r, hr, hi⟩
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hi⟩

/-- An occurrence or `await` of a root is in the fragment exactly when the root is. -/
theorem root_in {f : Span} {r : Es} {it : Item} {sp : Span} {c : Es.Ctx}
    (hl : legal true .eval r = true) (hf : within f r.span = true ∨ apart f r.span = true)
    (hi : it ∈ walk .expr Es.Ctx.root r) (hs : spot it = some (sp, c)) (hw : within f sp = true) :
    within f r.span = true := by
  obtain ⟨h1, h2, _, _⟩ := spot_in r true .expr Es.Ctx.root hl hi hs
  rcases hf with hf | hf
  · exact hf
  · rw [within_iff] at h1 hw
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at hf
    omega

/-- What `isFreeIn` and `fragClassNames` ask of the resolution of a name in the scopes `ch` of an
    occurrence, when every scope of `ch` that the trees create is in the fragment: that every
    declaration of the name in one of these scopes is outside the trees (sec-resolvebinding). -/
theorem free_iff {ds : List Decl} {ch l : List ScopeId} {f : Span} (n : String)
    (hc : ch = l ++ [outerScope]) (hl : ∀ s ∈ l, within f s.sp = true ∧ s.tag ≠ .outer) :
    (match resolveIn ds ch n with
      | none => true
      | some d => !scopeIn f d.scope) = true ↔
      ∀ d ∈ ds, d.name = n → d.scope ∈ ch → d.scope.tag = .outer := by
  have hin : ∀ s ∈ l, scopeIn f s = true := by
    intro s hs
    obtain ⟨h1, h2⟩ := hl s hs
    unfold scopeIn
    rw [h1, Bool.and_true]
    cases ht : s.tag <;> first | rfl | exact absurd ht h2
  cases hr : resolveIn ds ch n with
  | none =>
    simp only [true_iff]
    intro d hd hn hs
    exact absurd hn (resolveIn_none ds n ch hr _ hs d hd rfl)
  | some d0 =>
    obtain ⟨a, b, he, hd0, hn0, ha⟩ := resolveIn_innermost ds n ch d0 hr
    simp only
    constructor
    · intro h d hd hn hs
      have h0 : d0.scope ∉ l := by
        intro hm; rw [hin _ hm] at h; cases h
      -- the declaration found is outside, so no scope of the trees declares the name
      rw [hc] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exfalso
        have hsplit : l ++ [outerScope] = a ++ d0.scope :: b := hc ▸ he
        have hla : ∀ x ∈ l, x ∈ a := by
          rcases List.append_eq_append_iff.mp hsplit with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
          · intro x hx; rw [h1]; exact List.mem_append_left _ hx
          · cases c' with
            | nil => intro x hx; simpa [h1] using hx
            | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at h2
              exact absurd (by rw [h1, h2.1]; exact List.mem_append_right _ List.mem_cons_self) h0
        exact ha _ (hla _ hs) d hd rfl hn
      · rw [List.mem_singleton.mp hs]; rfl
    · intro h
      have := h d0 hd0 hn0 (by rw [he]; exact List.mem_append_right _ List.mem_cons_self)
      unfold scopeIn
      rw [this]; rfl

theorem isFreeIn_eq (ds : List Decl) (f : Span) (r : Ref) :
    isFreeIn ds f r = (match resolveIn ds r.ctx.chain r.name with
      | none => true
      | some d => !scopeIn f d.scope) := rfl

/-- The chain and the function bodies around an occurrence or `await` of a tree in a fragment. -/
theorem ctx_in {f : Span} {r : Es} {it : Item} {sp : Span} {c : Es.Ctx}
    (hl : legal true .eval r = true) (hi : it ∈ walk .expr Es.Ctx.root r)
    (hs : spot it = some (sp, c)) (hw : within f r.span = true) :
    within f sp = true ∧
      (∃ l, c.chain = l ++ [outerScope] ∧ ∀ s ∈ l, within f s.sp = true ∧ s.tag ≠ .outer) ∧
      ∀ x ∈ c.fns, within f x.sp = true := by
  obtain ⟨h1, _, ⟨l, hc, hls⟩, ⟨l2, hfn, hfs⟩⟩ := spot_in r true .expr Es.Ctx.root hl hi hs
  refine ⟨within_trans hw h1, ⟨l, hc, fun s hs => ⟨within_trans hw (hls s hs).1, (hls s hs).2⟩⟩, ?_⟩
  intro x hx
  rw [hfn] at hx
  exact within_trans hw (hfs x (by simpa [Ctx.root] using hx))

/-- The condition of `readOk` on a covered fragment. -/
theorem readOk_covered {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    {g : PlacedGroup} (h : readOk gs t s f = true) (hg : groupAt gs f.span = some g) :
    (t.fragment? f).isSome = true ∧
      ∀ r ∈ g.roots, within f.span r.span = true ∨ apart f.span r.span = true := by
  unfold readOk at h
  rw [hg] at h
  simpa using h

/-- The condition of `readOk` on a fragment that no group covers. -/
theorem readOk_empty {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    (h : readOk gs t s f = true) (hg : groupAt gs f.span = none) :
    (uSyn gs t).references f = [] ∧ (uSyn gs t).topLevelAwait f = false ∧
      (uSt gs t s).classNames f = [] := by
  unfold readOk at h
  rw [hg] at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem groupAt_mem {gs : List PlacedGroup} {s : Span} {g : PlacedGroup}
    (h : groupAt gs s = some g) : g ∈ gs := List.mem_of_find?_eq_some h

/-! ## The answers as relations on the trees -/

/-- **ContainsTopLevelAwait on the syntax trees** (sec-containstoplevelawait): the oracle of the
    unified check answers that a fragment has a top-level `await` exactly when a syntax tree of
    the fragment contains an `AwaitExpression` that no function node of the tree contains. -/
theorem topLevelAwait_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    (hl : ∀ g ∈ gs, ∀ r ∈ g.roots, legal true .eval r = true) (h : readOk gs t s f = true) :
    (uSyn gs t).topLevelAwait f = true ↔ ∃ r ∈ treesAt gs f, ∃ sp, AwaitIn r sp := by
  unfold treesAt
  cases hg : groupAt gs f.span with
  | none => simp [(readOk_empty h hg).2.1]
  | some g =>
    obtain ⟨ht, hr⟩ := readOk_covered h hg
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht
    have hs := (fragment?_some he).2.2
    rw [uSyn_topLevelAwait, he]
    simp only [Option.map_some, Option.elim, derivedEntry, hs, hg, fragmentEntry]
    unfold fragAwait
    rw [List.any_eq_true]
    constructor
    · rintro ⟨it, hit, hp⟩
      split at hp
      · rename_i sp c fa
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
        obtain ⟨⟨rfl, hw⟩, hfn⟩ := hp
        obtain ⟨r, hrm, hi⟩ := mem_analyze.mp hit
        have hlr := hl g (groupAt_mem hg) r hrm
        have hrw := root_in hlr (hr r hrm) hi rfl hw
        obtain ⟨_, _, hfs⟩ := ctx_in hlr hi rfl hrw
        have : c.fns = [] := by
          unfold fnsIn at hfn
          rwa [List.filter_eq_self.mpr hfs] at hfn
        exact ⟨r, List.mem_filter.mpr ⟨hrm, hrw⟩, sp,
          (awaitK_iff r true .eval sp hlr).mp (recorded_await r .expr Es.Ctx.root ⟨c, hi, this⟩)⟩
      · cases hp
    · rintro ⟨r, hrm, sp, ha⟩
      obtain ⟨hrm, hrw⟩ := List.mem_filter.mp hrm
      have hlr := hl g (groupAt_mem hg) r hrm
      obtain ⟨c, hi, hfn⟩ := await_recorded ((awaitK_iff r true .eval sp hlr).mpr ha) .expr
        Es.Ctx.root rfl
      refine ⟨_, mem_analyze.mpr ⟨r, hrm, hi⟩, ?_⟩
      have hw := (ctx_in hlr hi rfl hrw).1
      simp [hw, fnsIn, hfn, Ctx.root]

/-- **The references of a fragment on the syntax trees** (sec-identifier-resolution,
    sec-freerunereference): the oracle of the unified check lists a reference with the name `n`
    exactly when `n` occurs, as an identifier, free in the trees of the fragment. -/
theorem references_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    (hl : ∀ g ∈ gs, ∀ r ∈ g.roots, legal true .eval r = true) (h : readOk gs t s f = true)
    (n : String) : (∃ r ∈ (uSyn gs t).references f, r.name = n) ↔ FreeIn gs f false n := by
  unfold FreeIn
  cases hg : groupAt gs f.span with
  | none => simp [(readOk_empty h hg).1]
  | some g =>
    obtain ⟨ht, hr⟩ := readOk_covered h hg
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht
    have hs := (fragment?_some he).2.2
    rw [uSyn_references, he]
    simp only [Option.map_some, Option.elim, derivedEntry, hs, hg, fragmentEntry]
    unfold fragReferences
    constructor
    · rintro ⟨r0, hr0, hn⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr0
      simp only at hn
      obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
      rw [Bool.and_eq_true] at hp
      obtain ⟨it, hit, hix⟩ := List.mem_filterMap.mp hx
      cases it <;> simp only [Option.some.injEq, reduceCtorEq] at hix
      subst hix
      simp only at hn hp
      subst hn
      obtain ⟨r, hrm, hi⟩ := mem_analyze.mp hit
      have hlr := hl g (groupAt_mem hg) r hrm
      have hrw := root_in hlr (hr r hrm) hi rfl hp.1
      obtain ⟨_, ⟨l, hc, hls⟩, _⟩ := ctx_in hlr hi rfl hrw
      refine ⟨g, rfl, r, hrm, hrw, _, hi, _, _, rfl, ?_⟩
      have h2 := hp.2
      rw [isFreeIn_eq] at h2
      exact (free_iff _ hc hls).mp h2
    · rintro ⟨g', hg', r, hrm, hrw, it, hi, sp, c, ho, hd⟩
      cases hg'
      have hlr := hl g (groupAt_mem hg) r hrm
      obtain ⟨hw, ⟨l, hc, hls⟩, _⟩ := ctx_in hlr hi (spot_of_occ ho) hrw
      cases it <;> simp only [occOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
        Bool.true_eq_false, false_and] at ho
      obtain ⟨-, rfl, rfl, rfl⟩ := ho
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr
        ⟨List.mem_filterMap.mpr ⟨_, mem_analyze.mpr ⟨r, hrm, hi⟩, rfl⟩, ?_⟩, rfl⟩, rfl⟩
      rw [Bool.and_eq_true]
      exact ⟨hw, by rw [isFreeIn_eq]; exact (free_iff _ hc hls).mpr hd⟩

/-- **The class expression names of a fragment on the syntax trees**
    (scope.dollar.class-expression, sec-freerunereference), as `references_iff`. -/
theorem classNames_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {f : Js}
    (hl : ∀ g ∈ gs, ∀ r ∈ g.roots, legal true .eval r = true) (h : readOk gs t s f = true)
    (n : String) : (∃ i ∈ (uSt gs t s).classNames f, i.name = n) ↔ FreeIn gs f true n := by
  unfold FreeIn
  cases hg : groupAt gs f.span with
  | none => simp [(readOk_empty h hg).2.2]
  | some g =>
    obtain ⟨ht, hr⟩ := readOk_covered h hg
    rw [classNames_covered hg ht]
    unfold fragClassNames
    constructor
    · rintro ⟨i, hi, hn⟩
      obtain ⟨it, hit, hix⟩ := List.mem_filterMap.mp hi
      cases it <;> simp only [reduceCtorEq] at hix
      rename_i n0 sp0 c0
      rw [Option.ite_none_right_eq_some] at hix
      obtain ⟨hp, hix⟩ := hix
      cases hix
      simp only at hn
      subst hn
      rw [Bool.and_eq_true] at hp
      obtain ⟨r, hrm, hi⟩ := mem_analyze.mp hit
      have hlr := hl g (groupAt_mem hg) r hrm
      have hrw := root_in hlr (hr r hrm) hi rfl hp.1
      obtain ⟨_, ⟨l, hc, hls⟩, _⟩ := ctx_in hlr hi rfl hrw
      exact ⟨g, rfl, r, hrm, hrw, _, hi, _, _, rfl, (free_iff _ hc hls).mp hp.2⟩
    · rintro ⟨g', hg', r, hrm, hrw, it, hi, sp, c, ho, hd⟩
      cases hg'
      have hlr := hl g (groupAt_mem hg) r hrm
      obtain ⟨hw, ⟨l, hc, hls⟩, _⟩ := ctx_in hlr hi (spot_of_occ ho) hrw
      cases it <;> simp only [occOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
        Bool.false_eq_true, false_and] at ho
      rename_i n0 sp0 c0
      obtain ⟨-, rfl, rfl, rfl⟩ := ho
      refine ⟨⟨n0, sp0⟩, List.mem_filterMap.mpr ⟨_, mem_analyze.mpr ⟨r, hrm, hi⟩, ?_⟩, rfl⟩
      simp only [hw, Bool.true_and]
      exact ite_eq_left ((free_iff _ hc hls).mpr hd)

end SvelteStatic.Pkg01SourceText01
