/-
  Annex D.3 (SvelteStatic), work package 14-element-directives-02: whole components whose template is
  one of the elements that use.syntax, class.syntax, style.syntax and attach.syntax list, with any
  number of `use:`, `class:` and `style:` directives and attach tags.

  `items_accepted`: `check` reports no error for such a component exactly when no early error of
  these items (`ItemError`) applies and no two `class:` or `style:` directives have the same name
  (attr.duplicate, style.duplicate). See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg14ElementDirectives02

namespace SvelteStatic.Pkg14ElementDirectives02

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike RegularLike form_beq)
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems Quiet PlainName PlainExpr Site SiteVisit site_visit
  attrFrags_js quiet_template NoEvents site_wide site_error visit_exists Accepted Bare bare_accepted
  ThisAttr)

/-! ## Several items -/

section
variable (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)

/-- The rules of an element for a start tag with any number of these items before and after the
    items `m`: those for `m` and the early errors of each item. -/
theorem adds_all {l m r : List AttrItem} (hl : ∀ i ∈ l, ElementItem i) (hr : ∀ i ∈ r, ElementItem i)
    (hh : Hosts v.ancestors e) (D : Diagnostic) :
    D ∈ x.elementDiags v ign (withItems e (l ++ m ++ r)) ↔
      D ∈ x.elementDiags v ign (withItems e m) ∨ ∃ i ∈ l ++ r, ItemError x.syn e i D := by
  have right : ∀ (r m : List AttrItem), (∀ i ∈ r, ElementItem i) →
      (D ∈ x.elementDiags v ign (withItems e (m ++ r)) ↔
        D ∈ x.elementDiags v ign (withItems e m) ∨ ∃ i ∈ r, ItemError x.syn e i D) := by
    intro r
    induction r with
    | nil => intro m _; simp
    | cons i r ih =>
      intro m h
      rw [adds x v ign e m r (h i List.mem_cons_self) hh D, ih m fun i hi => h i (List.mem_cons_of_mem _ hi)]
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [or_assoc]
      exact or_congr Iff.rfl or_comm
  have left : ∀ (l m : List AttrItem), (∀ i ∈ l, ElementItem i) →
      (D ∈ x.elementDiags v ign (withItems e (l ++ m)) ↔
        D ∈ x.elementDiags v ign (withItems e m) ∨ ∃ i ∈ l, ItemError x.syn e i D) := by
    intro l
    induction l with
    | nil => intro m _; simp
    | cons i l ih =>
      intro m h
      rw [show i :: l ++ m = [] ++ i :: (l ++ m) from rfl, adds x v ign e [] (l ++ m) (h i List.mem_cons_self) hh D,
        List.nil_append, ih m fun i hi => h i (List.mem_cons_of_mem _ hi)]
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [or_assoc]
      exact or_congr Iff.rfl or_comm
  rw [right r _ hr, left l m hl, or_assoc]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro (⟨i, h, h'⟩ | ⟨i, h, h'⟩)
    · exact ⟨i, List.mem_append_left _ h, h'⟩
    · exact ⟨i, List.mem_append_right _ h, h'⟩
  · rintro ⟨i, h, h'⟩
    rcases List.mem_append.mp h with h | h
    · exact .inl ⟨i, h, h'⟩
    · exact .inr ⟨i, h, h'⟩
end

/-! ## Components whose template is one element -/

/-- The names that an item refers to outside its expression are plain: the first part of the name
    of a `use:` directive (use.name.scope), and the name of a `class:` or `style:` directive without
    a value (class.shorthand, style.shorthand). A name with `$` is subject to the rules of
    sec-store-subscriptions, not to those of the directives. -/
def PlainRefs : AttrItem → Prop
  | .directive d => (d.kind = .use → PlainName (firstSegment d.name)) ∧
      (d.kind ≠ .use → d.value = none → PlainName d.name)
  | _ => True

/-- An element without content whose start tag has only attributes and the items of this file, with
    plain expressions and names (`PlainExpr`: no `await` outside functions, no name with `$`; the
    rules of chapters 03, 04 and 08 are about those). Nothing is assumed about the names, modifiers
    and values of the directives otherwise. -/
structure PlainElement (syn : JsSyntax) (st : JsStatic) (e : Element) : Prop where
  children : e.children = []
  items : ∀ i ∈ e.attributes, (∃ a, i = .attribute a) ∨ ElementItem i
  exprs : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js
  refs : ∀ i ∈ e.attributes, PlainRefs i
  name : e.form = .component → PlainName (firstSegment e.name)

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

theorem site_frag (he : PlainElement syn st e) (hp : p.Plain syn st src) {f : FragOcc}
    (hocc : f ∈ fragOccs st (p.component src ts e)) :
    PlainExpr syn st f.js ∧ (∀ n, resolve f.env n = none) ∧ f.role ≠ .declaration ∧
      f.place ≠ .moduleScript := by
  have h0 : fragOccs st (p.component src ts e) = (fragVisits st (p.component src ts e)).flatMap
      (fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors)) := rfl
  obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp (h0 ▸ hocc)
  clear h0
  cases site_visit he.children hv with
  | element _ hn _ hr _ =>
    rw [hn, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf
    obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨⟨g, hg, hj⟩, henv, hrole⟩ := attrFrags_js hf
    refine ⟨hj ▸ he.exprs i hi g hg, by rw [henv]; exact hr, hrole, ?_⟩
    rcases he.items i hi with ⟨a, rfl⟩ | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
      intro h; cases h
    · cases h with
      | attach => cases List.mem_singleton.mp hf; intro h; cases h
      | directive =>
        unfold attrFrags at hf
        dsimp only at hf
        split at hf
        · cases hf
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
          intro h; cases h
  | content hn => rw [hn] at hf; cases hf
  | block hs _ hn hr _ =>
    subst hs
    rw [hn] at hf
    cases List.mem_singleton.mp hf
    exact ⟨hp.1, hr, (by intro h; cases h), by intro h; cases h⟩

theorem site_ref (he : PlainElement syn st e) (hp : p.Plain syn st src) {r : RefOcc}
    (hr : r ∈ refOccs syn st (p.component src ts e)) : PlainName r.name ∧ r.binding = none := by
  unfold refOccs at hr
  dsimp only at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h1, h2, _, h4⟩ := site_frag he hp hf
    have : ¬ (f.place == .moduleScript) = true := by
      intro h; apply h4; revert h; cases f.place <;> intro h <;> first | rfl | cases h
    rw [ite_eq_right this] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨h1.names x hx, h2 _⟩
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    cases site_visit he.children hv with
    | content hn => rw [nameRefs, hn] at hr; cases hr
    | block _ _ hn => rw [nameRefs, hn] at hr; cases hr
    | element _ hn _ hres _ =>
      rw [nameRefs, hn] at hr
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hr
      rcases hr with hr | hr
      · split at hr
        · rename_i hc
          cases List.mem_singleton.mp hr
          exact ⟨he.name ((form_beq _ _).mp hc), hres _⟩
        · cases hr
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        have hn := he.refs i hi
        rcases he.items i hi with ⟨a, rfl⟩ | h
        · cases hr
        · cases h with
          | attach => cases hr
          | @directive d hk =>
            rcases hk with hk | hk | hk
            · simp only [hk] at hr
              cases List.mem_singleton.mp hr
              exact ⟨hn.1 hk, hres _⟩
            all_goals
              simp only [hk] at hr
              split at hr
              · rename_i hv
                cases List.mem_singleton.mp hr
                exact ⟨hn.2 (by rw [hk]; decide) (Option.isNone_iff_eq_none.mp hv), hres _⟩
              · cases hr

theorem content_nil (he : PlainElement syn st e) :
    Ctx.frameDuplicates (contentFrame st e.form e.attributes []) = [] := by
  have : ∀ k, letBindings st k e.attributes = [] := by
    intro k
    refine List.flatMap_eq_nil_iff.mpr fun i hi => ?_
    rcases he.items i hi with ⟨a, rfl⟩ | h
    · rfl
    · cases h with
      | attach => rfl
      | directive hk => rcases hk with hk | hk | hk <;> simp only [hk] <;> rfl
  have hb : (contentFrame st e.form e.attributes []).bindings = [] := by
    unfold contentFrame plainFrame
    split
    · simp only [this]; rfl
    · simp only [this]; rfl
  unfold Ctx.frameDuplicates
  rw [hb]; rfl

/-- A component whose template is one such element without duplicate names is quiet: no rule
    outside the elements of its template reports an error. -/
theorem site_quiet (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hd : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []) :
    Quiet syn st (p.component src ts e) where
  scripts := rfl
  styles := rfl
  options := rfl
  names r hr := (site_ref he hp hr).1
  assigned r hr _ := (site_ref he hp hr).2
  declared f hf := (site_frag he hp hf).1.declared
  once f hf := (site_frag he hp hf).1.once
  await f hf := (site_frag he hp hf).1.await
  classes f hf := (site_frag he hp hf).1.classes
  labels f hf := (site_frag he hp hf).1.labels
  roles f hf := (site_frag he hp hf).2.2.1
  root := by cases p <;> (intro b hb; cases hb)
  binds v hv e' hn d hd := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h =>
      rw [h] at hn; cases List.mem_singleton.mp hn
      rcases he.items _ hd with ⟨a, h⟩ | h
      · cases h
      · cases h with
        | directive hk => rcases hk with hk | hk | hk <;> rw [hk] <;> decide
  frames v hv fr hfr := by
    cases site_visit he.children hv with
    | content _ h => rw [h fr hfr]; exact content_nil he
    | block _ _ _ _ h => unfold Ctx.frameDuplicates; rw [h fr hfr]; rfl
    | element _ _ _ _ h => unfold Ctx.frameDuplicates; rw [h fr hfr]; rfl
  contexts v hv b hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn
  renders v hv t hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn
  attributes v hv e' hn := by
    cases site_visit he.children hv with
    | content h => rw [h] at hn; cases hn
    | block _ _ h => rw [h] at hn; cases List.mem_singleton.mp hn
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn; exact hd
end

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

theorem site_diag (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hd : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = [])
    (hev : NoEvents e.attributes) (hopt : e.form ≠ .options) {D : Diagnostic}
    (h : D ∈ check syn st o (p.component src ts e)) :
    ∃ v ign, v.kind = p.kind ∧ v.ancestors = p.ancestors ∧
      D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v ign e := by
  rcases quiet_template o (site_quiet he hp hd) h with ⟨v, hv, h⟩ | h
  · cases site_visit he.children hv with
    | element h1 h2 h3 =>
      refine ⟨v, Ctx.nodeIgnores (mkCtx syn st o (p.component src ts e)) v 0, h1, h3, ?_⟩
      unfold Ctx.fragmentDiags at h
      dsimp only at h
      rw [h2] at h
      revert h
      cases v.kind.isClause <;> simp [List.zipIdx]
    | content h1 _ h3 =>
      unfold Ctx.fragmentDiags at h
      dsimp only at h
      rw [h1, h3] at h
      cases h
    | @block t b s h1 h2 h3 =>
      unfold Ctx.fragmentDiags at h
      dsimp only at h
      rw [h2, h3] at h
      simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        FragKind.isClause] at h
      subst h1
      have : Ctx.spaceAfterBrace (mkCtx syn st o ((Site.inIf t b s).component src ts e)) b = false :=
        hp.2
      simp only [List.any_cons, List.any_nil, this, Bool.or_false, Bool.and_false] at h
      cases h
  · rw [site_wide syn st o he.children hev hopt] at h; cases h

/-- attr.duplicate, style.duplicate: a repeated name is an error of `check`. -/
theorem duplicate_error (hch : e.children = [])
    (hd : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) ≠ []) :
    ∃ D ∈ check syn st o (p.component src ts e), D.severity = .error := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hd
  obtain ⟨v, hv, hn⟩ : ∃ v ∈ fragVisits st (p.component src ts e), Node.element e ∈ v.nodes := by
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    cases hch
    cases p with
    | top => exact ⟨_, List.mem_cons_self, List.mem_singleton.mpr rfl⟩
    | inIf t b s => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_singleton.mpr rfl⟩
  refine ⟨diag .attribute_duplicate s, ?_, rfl⟩
  have h1 : diag .attribute_duplicate s ∈
      (mkCtx syn st o (p.component src ts e)).checkAttributeDuplicates := by
    unfold Ctx.checkAttributeDuplicates
    refine List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_flatMap.mpr ⟨e, ?_, hs⟩, rfl⟩)
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_filterMap.mpr ⟨_, hn, rfl⟩⟩)
  have hb : diag .attribute_duplicate s ∈ (mkCtx syn st o (p.component src ts e)).base := by
    simp only [Ctx.base, List.mem_append, h1, true_or, or_true]
  unfold check
  exact List.mem_filter.mpr ⟨List.mem_append_left _ hb, by simp [suppressed_error _ (diag .attribute_duplicate s) rfl]⟩

/-- The elements of the clauses have the rules of `Hosts`. -/
theorem bare_hosts (hb : Bare p e) (hs : Ctx.isSlotElement p.ancestors e = false) :
    Hosts p.ancestors e ∧ e.form ≠ .options := by
  have ht : Ctx.isTitleElement p.ancestors e = false := by
    cases p <;> simp [Ctx.isTitleElement, Ctx.enclosing, Site.ancestors]
  cases hb with
  | regular h | component h | window h | document h | body h | self h | element h | svelteComponent h =>
    exact ⟨⟨by simp [h], by simp [h], by simp [h], hs, ht⟩, by simp [h]⟩

/-- **use.syntax, class.syntax, style.syntax, attach.syntax, on each listed element**: let the
    template of a component be a regular element, a `svelte:element`, `svelte:window`,
    `svelte:document`, `svelte:body`, a component, `svelte:component` or `svelte:self` (`Bare`; not a
    slot element), with any number of `use:`, `class:` and `style:` directives and attach tags `l`
    before and `r` after its `this` attribute, if it has one, whose expressions and names are plain.
    `check` reports no error for it, in either mode, exactly when no early error of
    sec-use-directive-early-errors, sec-class-directive-early-errors,
    sec-style-directive-early-errors and sec-attach-tag-early-errors applies to an item
    (`ItemError`) and no two `class:` directives and no two `style:` directives have the same name
    (attr.duplicate, style.duplicate). -/
theorem items_accepted {l r : List AttrItem} (hb : Bare p e)
    (hslot : Ctx.isSlotElement p.ancestors e = false)
    (hl : ∀ i ∈ l, ElementItem i) (hr : ∀ i ∈ r, ElementItem i) (hp : p.Plain syn st src)
    (hx : ∀ i ∈ l ++ e.attributes ++ r, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js)
    (hn : ∀ i ∈ l ++ r, PlainRefs i) :
    errors (check syn st o (p.component src ts (withItems e (l ++ e.attributes ++ r)))) = [] ↔
      (∀ i ∈ l ++ r, ∀ D, ¬ ItemError syn e i D) ∧
        Ctx.laterDuplicates ((l ++ e.attributes ++ r).filterMap Ctx.attrKey) = [] := by
  obtain ⟨hh, hopt⟩ := bare_hosts hb hslot
  have hattr : ∀ i ∈ e.attributes, ∃ a, i = .attribute a ∧ ThisAttr a := by
    intro i hi
    rcases hb.attributes with h | ⟨a, h, ha⟩ <;> rw [h] at hi
    · cases hi
    · exact ⟨a, List.mem_singleton.mp hi, ha⟩
  have hmem : ∀ i ∈ l ++ e.attributes ++ r, i ∈ e.attributes ∨ (i ∈ l ++ r ∧ ElementItem i) := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact .inr ⟨List.mem_append_left _ hi, hl i hi⟩
      · exact .inl hi
    · exact .inr ⟨List.mem_append_right _ hi, hr i hi⟩
  have he : PlainElement syn st (withItems e (l ++ e.attributes ++ r)) :=
    { children := hb.children
      items := fun i hi => (hmem i hi).elim (fun h => (hattr i h).elim fun a h => .inl ⟨a, h.1⟩) fun h => .inr h.2
      exprs := hx
      refs := fun i hi => (hmem i hi).elim (fun h => by obtain ⟨a, rfl, -⟩ := hattr i h; trivial) fun h => hn i h.1
      name := hb.name }
  have hev : NoEvents (withItems e (l ++ e.attributes ++ r)).attributes := by
    intro a ha
    rcases hmem _ ha with h | ⟨-, h⟩
    · obtain ⟨a', h, h1, -⟩ := hattr _ h
      cases h
      have : ("this" : String).startsWith "on" = false := by decide +kernel
      simp [Ctx.isEventAttribute, h1, this]
    · cases h
  have hsame : withItems e e.attributes = e := by cases e; rfl
  constructor
  · intro h
    have hno : ∀ D ∈ check syn st o (p.component src ts (withItems e (l ++ e.attributes ++ r))),
        D.severity ≠ .error := by
      intro D hD hs
      have := List.filter_eq_nil_iff.mp h D hD
      simp [hs] at this
    constructor
    · intro i hi D hD
      obtain ⟨v, hv, h1, h2⟩ := visit_exists (st := st) (p := p) (src := src) (ts := ts) he.children
      refine hno D (site_error syn st o he.children hD.severity hv h1 ?_) hD.severity
      exact (adds_all _ v _ e hl hr (h2 ▸ hh) D).mpr (.inr ⟨i, hi, hD⟩)
    · refine Classical.byContradiction fun hd => ?_
      obtain ⟨D, hD, hs⟩ := duplicate_error (p := p) (src := src) (ts := ts)
        (e := withItems e (l ++ e.attributes ++ r)) syn st o he.children hd
      exact hno D hD hs
  · rintro ⟨h1, h2⟩
    refine List.filter_eq_nil_iff.mpr fun D hD hs => ?_
    obtain ⟨v, ign, h3, h4, h5⟩ := site_diag syn st o he hp h2 hev hopt hD
    rcases (adds_all _ v ign e hl hr (h4 ▸ hh) D).mp h5 with h | ⟨i, hi, h⟩
    · rw [hsame] at h
      exact bare_accepted hb _ v ign h3 h4 D h (by simpa using hs)
    · exact h1 i hi D h
end
end SvelteStatic.Pkg14ElementDirectives02
