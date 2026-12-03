/-
  Annex D.8 (SvelteStyle): the concrete render of `svelte-model css-int` is a possible render of
  `RendI` (sec-annex-d-style-executable, sec-css-analysis-template). The executable that writes
  the expected values of the generated tests `90-formal-style-int` renders a template with
  `renderI` and marks the scope with `documentI`; this file proves that, for every template whose
  blocks pick a fragment that exists or may be absent (`picksOK`) and whose attributes have
  concrete values allowed by the oracle, the elements below `main` of `documentI` are a render of
  `RendI`, so that the theorems of `IntegSiblings.lean` and `IntegPrune.lean` apply to the
  documents the tests check (`documentI_rendersI`, `cssInt_sound`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegCommand
import SvelteStyle.IntegPrune

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## Templates the concrete render handles -/

mutual

/-- The fields `pick` of the blocks of a node choose a fragment that exists, or the block has an
    absent fragment (sec-css-analysis-template: an if, await or key block renders one of its
    fragments, or nothing if a fragment is absent); a `root` node does not occur inside a
    template. -/
def picksOK : Node → Bool
  | .el _ _ _ k => picksOKFrag k
  | .dyn _ _ _ k => picksOKFrag k
  | .cond fs pick => (decide (pick < fs.length) || fs.any Option.isNone) && picksOKFrags fs
  | .each b a _ => picksOKFrag b && picksOKOpt a
  | .comp k => picksOKFrag k
  | .root _ => false
  | _ => true

/-- `picksOK` for the fragments of a block (sec-css-analysis-template). -/
def picksOKFrags : List (Option (List Node)) → Bool
  | [] => true
  | f :: fs => picksOKOpt f && picksOKFrags fs

/-- `picksOK` for an optional fragment (sec-css-analysis-template). -/
def picksOKOpt : Option (List Node) → Bool
  | none => true
  | some f => picksOKFrag f

/-- `picksOK` for the nodes of a fragment (sec-css-analysis-template). -/
def picksOKFrag : List Node → Bool
  | [] => true
  | m :: ms => picksOK m && picksOKFrag ms

end

/-- The attributes of every element of a render target have the concrete values of the render
    among the values the oracle allows (sec-attribute-runtime-client). -/
def ConcreteOK (O : AttrOracle) (tgt : RTarget) : Prop :=
  ∀ x ∈ elemsOf tgt, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs)

/-! ## Lemmas about the concrete render -/

theorem renderPickI_eq (cfg : CompMarkup) (html : List String) (n : Node) (c : List TFrame)
    (pick : Nat) : ∀ (fs : List (Option (List Node))) (i : Nat), i ≤ pick →
      renderPickI cfg html n c i pick fs =
        match fs[pick - i]? with
        | some (some f) => renderFragI cfg html n pick c 0 f
        | _ => [] := by
  intro fs
  induction fs with
  | nil => intro i _; simp [renderPickI]
  | cons f fs ih =>
    intro i hi
    rw [renderPickI]
    by_cases h : i = pick
    · subst h
      simp only [↓reduceIte, Nat.sub_self, List.getElem?_cons_zero]
      cases f <;> simp [renderOptI]
    · simp only [h, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      have : pick - i = (pick - (i + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]

theorem flatMap_range_succ {α : Type} (R : List α) (k : Nat) :
    (List.range (k + 1)).flatMap (fun _ => R) = R ++ (List.range k).flatMap (fun _ => R) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

theorem rendI_iter_range {O : AttrOracle} {c : List TFrame} {n : Node} {b : List Node}
    {R : List (Tree TRef)} (h : RendI O (.frag n 0 c 0 b) R) :
    ∀ k, RendI O (.iter c n b) ((List.range (k + 1)).flatMap fun _ => R) := by
  intro k
  induction k with
  | zero => simpa using RendI.iterOne h
  | succ k ih =>
    rw [flatMap_range_succ]
    exact RendI.iterMore h ih

theorem foreign_leaf' (tag : String) : Foreign (leaf tag) :=
  Foreign.mk rfl rfl (by simp)

/-! ## The concrete render is a render of `RendI` -/

mutual

/-- **The concrete render of a node is a render of `RendI`** (sec-annex-d-style-executable,
    sec-css-analysis-template): every element instance with `bears = false`, the markup of the
    component and the content of `{@html ...}` as elements that are not element instances. -/
theorem renderI_node (O : AttrOracle) (cfg : CompMarkup) (html : List String) :
    ∀ (n : Node) (c : List TFrame), picksOK n = true → ConcreteOK O (.node c n) →
      RendI O (.node c n) (renderI cfg html c n)
  | .el id tag as k, c, hw, hA => by
    have hk : RendI O (.frag (.el id tag as k) 0 c 0 k) (renderFragI cfg html (.el id tag as k) 0 c 0 k) :=
      renderI_frag O cfg html k (.el id tag as k) 0 c 0 (by simpa [picksOK] using hw)
        (fun x hx => hA x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hAs : AttrsOK O as (concreteAttrs as) := by
      simpa [Node.attrs] using hA ⟨.el id tag as k, c⟩ (by simp [elemsOf, nodeElems])
    rw [renderI]
    cases hs : slotSkip c as
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact RendI.el false hs hAs hk
    · simp only [↓reduceIte]
      cases hwr : cfg.slotWrap with
      | none => exact RendI.slotNone hs
      | some w =>
        exact RendI.slotIn false { tag := w, attrs := [], src := none, bears := false } hs rfl rfl
          hAs hk Around.here
  | .dyn id (some tag) as k, c, hw, hA => by
    have hk := renderI_frag O cfg html k (.dyn id (some tag) as k) 0 c 0 (by simpa [picksOK] using hw)
      (fun x hx => hA x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hAs : AttrsOK O as (concreteAttrs as) := by
      simpa [Node.attrs] using hA ⟨.dyn id (some tag) as k, c⟩ (by simp [elemsOf, nodeElems])
    rw [renderI]
    exact RendI.dyn tag false hAs hk
  | .dyn id none as k, c, _, _ => by
    rw [renderI]
    exact RendI.dynNone
  | .cond fs pick, c, hw, hA => by
    simp only [picksOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hw
    obtain ⟨hpick, hfs⟩ := hw
    rw [renderI, renderPickI_eq cfg html _ c pick fs 0 (Nat.zero_le _), Nat.sub_zero]
    cases hg : fs[pick]? with
    | none =>
      have hn : none ∈ fs := by
        rcases hpick with h | ⟨x, hx, hxn⟩
        · exact absurd hg (by simp [h])
        · cases x with
          | none => exact hx
          | some _ => simp at hxn
      exact RendI.condNone hn
    | some o =>
      cases o with
      | none => exact RendI.condNone (List.mem_of_getElem? hg)
      | some f =>
        have := renderI_frags O cfg html fs (.cond fs pick) c 0 hfs
          (fun x hx => hA x (by simpa [elemsOf, nodeElems] using hx)) pick f (by simpa using hg)
        simp only [Nat.zero_add] at this
        exact RendI.cond hg this
  | .each b a count, c, hw, hA => by
    simp only [picksOK, Bool.and_eq_true] at hw
    rw [renderI]
    by_cases h0 : count = 0
    · subst h0
      simp only [↓reduceIte]
      cases a with
      | none => simp only [renderOptI]; exact RendI.eachNone
      | some f =>
        simp only [renderOptI]
        exact RendI.eachAlt (renderI_frag O cfg html f _ 1 c 0 (by simpa [picksOKOpt] using hw.2)
          (fun x hx => hA x (by simp [elemsOf, nodeElems, optElems] at hx ⊢; exact Or.inr hx)))
    · simp only [h0, ↓reduceIte]
      have hb := renderI_frag O cfg html b (.each b a count) 0 c 0 hw.1
        (fun x hx => hA x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inl hx))
      obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by omega⟩
      exact RendI.eachIter (rendI_iter_range hb k)
  | .comp k, c, hw, hA => by
    have hk := renderI_frag O cfg html k (.comp k) 0 c 0 (by simpa [picksOK] using hw)
      (fun x hx => hA x (by simpa [elemsOf, nodeElems] using hx))
    rw [renderI]
    refine RendI.comp hk (Around.pad (fun t ht => ?_) (fun t ht => ?_) ?_)
    · obtain ⟨tag, -, rfl⟩ := List.mem_map.mp ht; exact foreign_leaf' tag
    · obtain ⟨tag, -, rfl⟩ := List.mem_map.mp ht; exact foreign_leaf' tag
    · cases cfg.wrap with
      | none => exact Around.here
      | some w => exact Around.wrap { tag := w, attrs := [], src := none, bears := false } rfl rfl Around.here
  | .html, c, _, _ => by
    rw [renderI]
    exact RendI.html fun t ht => by obtain ⟨tag, -, rfl⟩ := List.mem_map.mp ht; exact foreign_leaf' tag
  | .text, c, _, _ => by
    exact RendI.text
  | .root _, _, hw, _ => by simp [picksOK] at hw

/-- The concrete render of the nodes of a fragment is a render of `RendI`
    (sec-annex-d-style-executable). -/
theorem renderI_frag (O : AttrOracle) (cfg : CompMarkup) (html : List String) :
    ∀ (ns : List Node) (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat), picksOKFrag ns = true →
      ConcreteOK O (.frag owner fi c j ns) →
      RendI O (.frag owner fi c j ns) (renderFragI cfg html owner fi c j ns)
  | [], owner, fi, c, j, _, _ => by
    rw [renderFragI]
    exact RendI.nil
  | m :: ms, owner, fi, c, j, hw, hA => by
    simp only [picksOKFrag, Bool.and_eq_true] at hw
    rw [renderFragI]
    exact RendI.cons
      (renderI_node O cfg html m _ hw.1
        (fun x hx => hA x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)))
      (renderI_frag O cfg html ms owner fi c (j + 1) hw.2
        (fun x hx => hA x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)))

/-- The concrete render of the fragment at index `idx` of the fragments `fs` of `n` (the first at
    index `i`) is a render of `RendI` (sec-annex-d-style-executable). -/
theorem renderI_frags (O : AttrOracle) (cfg : CompMarkup) (html : List String) :
    ∀ (fs : List (Option (List Node))) (n : Node) (c : List TFrame) (i : Nat), picksOKFrags fs = true →
      (∀ x ∈ fragsElems n c i fs, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs)) →
      ∀ (idx : Nat) (f : List Node), fs[idx]? = some (some f) →
        RendI O (.frag n (i + idx) c 0 f) (renderFragI cfg html n (i + idx) c 0 f)
  | [], _, _, _, _, _, idx, f, hg => by simp at hg
  | none :: fs, n, c, i, hw, hA, idx, f, hg => by
    simp only [picksOKFrags, picksOKOpt, Bool.true_and] at hw
    cases idx with
    | zero => simp at hg
    | succ idx =>
      have := renderI_frags O cfg html fs n c (i + 1) hw
        (fun x hx => hA x (by simp [fragsElems, optElems, hx])) idx f (by simpa using hg)
      rwa [show i + 1 + idx = i + (idx + 1) by omega] at this
  | some g :: fs, n, c, i, hw, hA, idx, f, hg => by
    simp only [picksOKFrags, picksOKOpt, Bool.and_eq_true] at hw
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      exact renderI_frag O cfg html g n (i + 0) c 0 hw.1
        (fun x hx => hA x (by simp [fragsElems, optElems] at hx ⊢; exact Or.inl hx))
    | succ idx =>
      have := renderI_frags O cfg html fs n c (i + 1) hw.2
        (fun x hx => hA x (by simp [fragsElems, optElems, hx])) idx f (by simpa using hg)
      rwa [show i + 1 + idx = i + (idx + 1) by omega] at this

end

/-! ## Marking the scope -/

theorem mark_info (m : Marks) (i : Info TRef) (ks : List (Tree TRef)) :
    documentI.mark m (.mk i ks) =
      .mk { i with bears := (i.src.map fun (s : TRef) => m.els.contains s.id).getD false }
        (ks.map (documentI.mark m)) := by
  rw [documentI.mark]

theorem mark_foreign (m : Marks) {t : Tree TRef} (h : Foreign t) : Foreign (documentI.mark m t) := by
  induction h with
  | @mk i kids hs hb _ ih =>
    rw [mark_info]
    refine Foreign.mk hs (by simp [hs]) (fun k hk => ?_)
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
    exact ih k' hk'

theorem mark_around (m : Marks) {ts G : List (Tree TRef)} (h : Around ts G) :
    Around (ts.map (documentI.mark m)) (G.map (documentI.mark m)) := by
  induction h with
  | here => exact Around.here
  | @pad G P Q hP hQ _ ih =>
    simp only [List.map_append]
    refine Around.pad (fun t ht => ?_) (fun t ht => ?_) ih
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact mark_foreign m (hP t' ht')
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact mark_foreign m (hQ t' ht')
  | @wrap G w hs hb _ ih =>
    simp only [List.map_cons, List.map_nil]
    rw [mark_info]
    exact Around.wrap _ hs (by simp [hs]) ih

/-- **Marking the element instances of a scoped element keeps a render of `RendI` a render of
    `RendI`** (css.scope.mark, sec-css-scoped-elements): `RendI` lets every element instance bear
    the scope or not, and elements that are not element instances never bear it. -/
theorem mark_rendI (O : AttrOracle) (m : Marks) {tgt : RTarget} {ts : List (Tree TRef)}
    (h : RendI O tgt ts) : RendI O tgt (ts.map (documentI.mark m)) := by
  induction h with
  | @el c id tag as k d ts b hs hA _ ih =>
    simp only [List.map_cons, List.map_nil]
    rw [mark_info]
    exact RendI.el _ hs hA ih
  | slotNone hs => exact RendI.slotNone hs
  | @slotIn c id tag as k d ts G b w hs hws hwb hA _ hG ih =>
    simp only [List.map_cons, List.map_nil]
    rw [mark_info]
    have hG' := mark_around m hG
    simp only [List.map_cons, List.map_nil] at hG'
    rw [mark_info] at hG'
    exact RendI.slotIn _ _ hs hws (by simp [hws]) hA ih hG'
  | dynNone => exact RendI.dynNone
  | @dyn c id rt as k d ts tag b hA _ ih =>
    simp only [List.map_cons, List.map_nil]
    rw [mark_info]
    exact RendI.dyn tag _ hA ih
  | condNone h => exact RendI.condNone h
  | cond hi _ ih => exact RendI.cond hi ih
  | eachNone => exact RendI.eachNone
  | eachAlt _ ih => exact RendI.eachAlt ih
  | eachIter _ ih => exact RendI.eachIter ih
  | compOwn hG =>
    exact RendI.compOwn fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact mark_foreign m (hG t' ht')
  | comp _ hG ih => exact RendI.comp ih (mark_around m hG)
  | html hG =>
    exact RendI.html fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact mark_foreign m (hG t' ht')
  | iterOne _ ih => exact RendI.iterOne ih
  | iterMore _ _ ih1 ih2 => simpa using RendI.iterMore ih1 ih2
  | text => exact RendI.text
  | nil => exact RendI.nil
  | cons _ _ ih1 ih2 => simpa using RendI.cons ih1 ih2

/-! ## The document of `css-int` -/

/-- The element `main` under which `css-int` renders the template (sec-annex-d-style-executable). -/
def mainI : Info TRef := { tag := "main", attrs := [] }

/-- **Theorem (the document of `css-int` is a possible render, sec-annex-d-style-executable,
    sec-css-analysis-template).** For every template whose blocks pick a fragment that exists or
    may be absent, and whose attributes have concrete values that the oracle allows, the elements
    that `documentI` renders below `main` are a render `F` of `RendI`, with the element instances
    of the scoped elements of `m` bearing the scope. So `sibHypDoc_integ`, `goodI_of_rendersI` and
    `prune_sound_integ` apply to the documents whose computed styles the generated tests check. -/
theorem documentI_rendersI (O : AttrOracle) (cfg : CompMarkup) (html : List String) (t : List Node)
    (m : Marks) (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs)) :
    ∃ F, RendersI O t F ∧
      documentI cfg html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] := by
  refine ⟨(renderI cfg html [] (.root t)).map (documentI.mark m), ?_, rfl⟩
  have hR := renderI_frag O cfg html t (.root t) 0 [] 0 hw
    (fun x hx => hA x (by simpa [elemsOf, elements, nodeElems] using hx))
  have := mark_rendI O m hR
  rw [renderI]
  exact this

/-- **Corollary (the selectors that match the document of `css-int` are kept,
    sec-prunestylesheet, sec-annex-d-style-executable).** Under the hypotheses of
    `documentI_rendersI`, for every complex selector of the extended fragment (OkRels) whose
    relative selectors match element instances, if it matches an element of the document that
    `css-int` renders (positions below `main`), PruneStyleSheet with the analysis `slotP` keeps
    it. -/
theorem cssInt_sound (O : AttrOracle) (o : Opq TRef) (cfg : CompMarkup) (html : List String)
    (t : List Node) (m : Marks) (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs))
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (fuel : Nat) (sx : Bool) :
    ∃ F, documentI cfg html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] ∧
      ∀ p ∈ treePos [] (.mk mainI F), matchesWith o req c p = true →
        c.id ∈ (pruneSlot sheet t fuel sx).used := by
  obtain ⟨F, hF, hdoc⟩ := documentI_rendersI O cfg html t m hw hA
  exact ⟨F, hdoc, fun p hp hm =>
    prune_sound_integ O o t sheet sel block hrule c hc hne hok hab hT F hF mainI rfl rfl req hreq
      p hp hm fuel sx⟩

end SvelteStyle.Integ
