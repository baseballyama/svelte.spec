/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the `class`, the `style` and the spread
  properties of an element, for all start tags, scopes and oracles.

  `want items k` is the value that an element with the items `items` has for the attribute `k` (package 03:
  the calls of an update bring it to this value). The theorems say what it is:

  * `class_value`, `class_as_dom`, `class_removed`, `class_scoped` (renderer.attr.class,
    renderer.css.scoping-class);
  * `style_value`, `style_as_dom` (renderer.attr.style);
  * `spread_value`, `spread_ignored` (renderer.attr.spread).
-/
import SvelteElements.Pkg22CustomRenderers04Items

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf)
open SvelteElements.Pkg22CustomRenderers03
open SvelteRender.Pkg14ElementDirectives03 (ValidName tokenSet attrTokens toClass mem_toClass mem_tokenSet
  lastValue)
open SvelteRender.Pkg14ElementDirectives04 (declarations winner)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

/-- What the theorems need of the oracle: Strings are not nullish, and undefined is (ECMA-262). -/
structure Law : Prop where
  str : StrLaw x.base
  undef : x.base.C.nullish x.base.C.undefined = true

theorem want_opt (L : Law x) {items : List (String × V)} {k : String} {s : Option String}
    (h : oget items k = some (ofOpt x.base s)) : want x.base items k = s.map x.base.C.ofString := by
  unfold want
  rw [h]
  cases s with
  | none => simp [Option.filter, ofOpt, L.undef]
  | some s => simp [Option.filter, ofOpt, L.str.nullish]

theorem want_none {items : List (String × V)} {k : String} (h : oget items k = none) :
    want x.base items k = none := by unfold want; rw [h]; rfl

/-! ## The class -/

/-- **The class is one String with the classes of ClassTokenSet, or no attribute** (renderer.attr.class,
    renderer.css.scoping-class): for the base `b` and the directives `ds` that a DOM element with the same
    start tag has (`startTag`), the attribute `class` of the element is a String `s` whose tokens are
    those of ClassTokenSet(b, ds) with the scoping class `hash` (sec-classtokenset), or absent, and then
    this set is empty. The class names are valid by the syntax of `class:` directives
    (sec-class-directive-syntax). -/
theorem class_value (L : Law x) {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items)
    (hv : ∀ n ∈ Pkg14ElementDirectives03.classNames its, ValidName n) (hh : ∀ n ∈ hash, ValidName n) :
    ∃ b ds s, Pkg14ElementDirectives03.startTag x.cls x.base.C dyn (vals sc) (its.filter isClassItem) = .ok (b, ds) ∧
      want x.base items "class" = s.map x.base.C.ofString ∧ (∀ n, n ∈ attrTokens s ↔ n ∈ tokenSet b hash ds) ∧
      (hash = none → ds = [] → s = b) := by
  obtain ⟨items0, raw, sp, c, s, h0, hr, _, hc, _, _, hg, _⟩ := items_get x h
  have hc' := hc
  obtain ⟨⟨b, ds⟩, h1, hc⟩ := E.bind_ok hc
  have hq := E.pure_ok hc
  have hnames : ∀ d ∈ ds, ValidName d.1 := by
    intro d hd
    refine hv _ ?_
    have : d.1 ∈ Pkg14ElementDirectives03.classNames (its.filter isClassItem) := by
      rw [← Pkg14ElementDirectives03.startTag_names h1]; exact List.mem_map_of_mem hd
    unfold Pkg14ElementDirectives03.classNames at this ⊢
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp this
    exact List.mem_filterMap.mpr ⟨i, (List.mem_filter.mp hi).1, he⟩
  dsimp only at hq
  unfold classOut at hq
  split at hq
  · rename_i he
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at he
    obtain ⟨rfl, rfl⟩ := he
    have ht : ∀ n, n ∈ attrTokens b ↔ n ∈ tokenSet b none [] := by
      intro n; cases b <;> simp [attrTokens, tokenSet]
    split at hq
    · subst hq
      exact ⟨b, [], b, h1, want_opt x L hg, ht, fun _ _ => rfl⟩
    · rename_i hn
      subst hq
      have hb : b = none := by cases b <;> simp_all
      subst hb
      exact ⟨none, [], none, h1, want_none x (hg.trans (class_none x h0 hr hc')), ht, fun _ _ => rfl⟩
  · rename_i he
    subst hq
    refine ⟨b, ds, _, h1, want_opt x L hg, mem_toClass hnames hh, fun e1 e2 => ?_⟩
    subst e1; subst e2; exact absurd rfl he

/-- **The classes are those of a DOM element** (renderer.attr.class): when an element of the DOM model with
    the same start tag and scoping class is mounted or updated in the same scope, from any earlier state,
    its class list has exactly the tokens of the String. -/
theorem class_as_dom (L : Law x) (HL : Pkg14ElementDirectives03.ClassLaws x.cls x.base.C) {dyn : Bool}
    {hash : Option String} {sc : EScope V} {its : List AttrItem} {items : List (String × V)}
    (h : itemsX x dyn hash sc its = .ok items) (hT : Pkg14ElementDirectives03.TagOK (hash, its))
    {st st' : Pkg14ElementDirectives03.ElSt V} (hw : Pkg14ElementDirectives03.Was hash its st)
    (he : Pkg14ElementDirectives03.elStep x.cls x.base.C dyn (vals sc) hash its st = .ok st') :
    ∃ s, want x.base items "class" = s.map x.base.C.ofString ∧
      ∀ n, n ∈ (Pkg14ElementDirectives03.Host.mk dyn hash its st').classList ↔ n ∈ attrTokens s := by
  obtain ⟨b, ds, s, h1, h2, h3, _⟩ := class_value x L h hT.names hT.scoping
  obtain ⟨b', ds', h4, hg⟩ := Pkg14ElementDirectives03.elStep_now HL hT hw he
  rw [class_items h4] at h1
  cases h1
  exact ⟨s, h2, fun n => (hg.tokens n).trans (h3 n).symm⟩

theorem wordFold_nil : ∀ (ds : List (String × Bool)), (∀ d ∈ ds, d.2 = false) → toClass none none ds = none := by
  intro ds hd
  have : ∀ (ds : List (String × Bool)), (∀ d ∈ ds, d.2 = false) →
      ds.foldl Pkg14ElementDirectives03.wordStep [] = [] := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro h
      obtain ⟨n, b⟩ := d
      have hb : b = false := h _ List.mem_cons_self
      subst hb
      rw [List.foldl_cons, show Pkg14ElementDirectives03.wordStep [] (n, false) = [] from by
        simp [Pkg14ElementDirectives03.wordStep, Pkg14ElementDirectives03.cutWord]]
      exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)
  unfold toClass
  rw [show Pkg14ElementDirectives03.withHash none none = [] from rfl, this ds hd]
  rfl

/-- **The attribute is removed when the value is null or undefined and there is no other class**
    (renderer.attr.class): no scoping class, and no directive with a truthy value. A scoping class or a
    directive that is on gives a class (`class_value` with `mem_tokenSet`). -/
theorem class_removed (L : Law x) {dyn : Bool} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn none sc its = .ok items) {ds : List (String × Bool)}
    (hb : Pkg14ElementDirectives03.startTag x.cls x.base.C dyn (vals sc) (its.filter isClassItem) = .ok (none, ds))
    (hd : ∀ d ∈ ds, d.2 = false) : want x.base items "class" = none := by
  obtain ⟨items0, raw, sp, c, s, h0, hr, _, hc, _, _, hg, _⟩ := items_get x h
  have hc' := hc
  obtain ⟨u, h1, hc⟩ := E.bind_ok hc
  replace hc := E.pure_ok hc
  rw [hb] at h1; cases h1
  cases c with
  | none => exact want_none x (hg.trans (class_none x h0 hr hc'))
  | some v =>
    have : v = none := by
      unfold classOut at hc
      split at hc
      · split at hc <;> cases hc; rfl
      · rw [wordFold_nil ds hd] at hc; cases hc; rfl
    subst this
    exact want_opt x L (s := none) hg

/-- **A null or undefined class value** (renderer.attr.class): on an element without a spread attribute whose
    `class` attribute is an unquoted expression with a value `v` that has no class String
    (sec-toclassattribute: null and undefined, `hc`), without a scoping class and with only `class:`
    directives that are off, the attribute `class` is removed. The `class` attribute is the only class item
    of a start tag without directives (attr.duplicate). -/
theorem class_nullish (L : Law x) {sc : EScope V} {its : List AttrItem} {items : List (String × V)}
    (h : itemsX x false none sc its = .ok items) (hns : its.any Pkg14ElementDirectives03.isSpread = false)
    {a : Attribute} (ha : Pkg14ElementDirectives03.classAttribute (its.filter isClassItem) = some a)
    {e : Js} {o : Bool} {r : Span} (hv : a.value = .expression e o r) {v : V} (hev : x.base.C.eval (vals sc) e = .ok v)
    (hc : x.base.C.classOf true v = .ok none) (hn : a.name = "class")
    (hd : Pkg14ElementDirectives03.classNames (its.filter isClassItem) ≠ [] ∨ its.filter isClassItem = [.attribute a])
    (hoff : ∀ d, AttrItem.directive d ∈ its → d.kind = .class_ → ∀ w,
      x.base.C.eval (vals sc) (Pkg14ElementDirectives03.condition d) = .ok w → x.base.C.truthy w = false) :
    want x.base items "class" = none := by
  obtain ⟨items0, raw, sp, c, s, h0, hr, _, hx, _⟩ := items_get x h
  obtain ⟨⟨b, ds⟩, h1, _⟩ := E.bind_ok hx
  have hb : b = none := by
    rcases hd with hd | hd
    · have := Pkg14ElementDirectives03.startTag_base h1 hd
      unfold Pkg14ElementDirectives03.IsBase at this
      rw [spread_class, hns, ha] at this
      simp only [Bool.false_eq_true, ite_false, hv, Pkg14ElementDirectives03.unquoted, Lower.avalOf,
        Pkg14ElementDirectives03.attrBase, classBase, hev, bind, Except.bind, hc] at this
      cases this; rfl
    · rw [hd] at h1
      simp only [Pkg14ElementDirectives03.startTag, Pkg14ElementDirectives03.lowered, Pkg14ElementDirectives03.ownItems,
        List.filter, Pkg14ElementDirectives03.isLowered, Lower.lowerAttrs, hn, beq_self_eq_true, ite_true, hv,
        Lower.avalOf, List.any, Pkg14ElementDirectives03.isSpread, Bool.false_or, Bool.false_eq_true, ite_false,
        Pkg14ElementDirectives03.classIn, List.foldlM, attrStep, classBase, hev, hc, bind, Except.bind, pure,
        Except.pure, List.isEmpty] at h1
      cases h1; rfl
  subst hb
  refine class_removed x L h h1 fun d hm => ?_
  have h2 := Pkg14ElementDirectives03.startTag_dirs h1
  obtain ⟨n, t⟩ := d
  have : ∀ (cs : List (String × Js)) (ds : List (String × Bool)), Pkg14ElementDirectives03.evalDirs x.base.C (vals sc) cs = .ok ds →
      (n, t) ∈ ds → ∃ e w, (n, e) ∈ cs ∧ x.base.C.eval (vals sc) e = .ok w ∧ t = x.base.C.truthy w := by
    intro cs
    induction cs with
    | nil => intro ds h hm; cases h; cases hm
    | cons q cs ih =>
      intro ds h hm
      obtain ⟨w, g1, h⟩ := E.bind_ok h
      obtain ⟨rest, g2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact ⟨_, w, List.mem_cons_self, g1, rfl⟩
      · obtain ⟨e, w, g3, g4⟩ := ih rest g2 hm
        exact ⟨e, w, List.mem_cons_of_mem _ g3, g4⟩
  obtain ⟨e', w, h3, h4, rfl⟩ := this _ _ h2 hm
  unfold Pkg14ElementDirectives03.conditions at h3
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp h3
  cases i with
  | directive d =>
    dsimp only at he
    split at he
    · rename_i hk
      cases he
      exact hoff d (List.mem_filter.mp hi).1 hk w h4
    · cases he
  | _ => cases he

/-- **The scoping class is one of the classes of the String** (renderer.css.scoping-class,
    renderer.attr.class): for an element with the scoping class `h`, which no `class:` directive names, the
    `class` attribute is a String that has the token `h`, whatever the other classes are, also without a
    `class` attribute. -/
theorem class_scoped (L : Law x) {dyn : Bool} {h : String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (hi : itemsX x dyn (some h) sc its = .ok items)
    (hv : ∀ n ∈ Pkg14ElementDirectives03.classNames its, ValidName n) (hh : ValidName h)
    (hn : h ∉ Pkg14ElementDirectives03.classNames its) :
    ∃ s, want x.base items "class" = some (x.base.C.ofString s) ∧ h ∈ classTokens s := by
  obtain ⟨b, ds, s, h1, h2, h3, _⟩ := class_value x L hi hv (by rintro n ⟨⟩; exact hh)
  have hm : h ∈ tokenSet b (some h) ds := by
    rw [mem_tokenSet]
    have : lastValue h ds = none := by
      cases hl : lastValue h ds with
      | none => rfl
      | some v =>
        have hm := List.mem_map_of_mem (f := (·.1)) (Pkg14ElementDirectives03.lastValue_mem hl)
        rw [Pkg14ElementDirectives03.startTag_names h1] at hm
        obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
        exact absurd (List.mem_filterMap.mpr ⟨i, (List.mem_filter.mp hi).1, he⟩) hn
    rw [this]
    exact .inr rfl
  have := (h3 h).mpr hm
  cases s with
  | none => cases this
  | some s => exact ⟨s, h2, this⟩

/-- **No other element has the scoping class** (renderer.css.scoping-class): without a scoping class, a class
    of the String is a token of the `class` value or the name of a `class:` directive. -/
theorem class_unscoped (L : Law x) {dyn : Bool} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (hi : itemsX x dyn none sc its = .ok items)
    (hv : ∀ n ∈ Pkg14ElementDirectives03.classNames its, ValidName n) :
    ∃ b ds s, Pkg14ElementDirectives03.startTag x.cls x.base.C dyn (vals sc) (its.filter isClassItem) = .ok (b, ds) ∧
      want x.base items "class" = s.map x.base.C.ofString ∧
      ∀ n ∈ attrTokens s, n ∈ attrTokens b ∨ n ∈ Pkg14ElementDirectives03.classNames its := by
  obtain ⟨b, ds, s, h1, h2, h3, _⟩ := class_value x L hi hv (by rintro n ⟨⟩)
  refine ⟨b, ds, s, h1, h2, fun n hn => ?_⟩
  have := (h3 n).mp hn
  rw [mem_tokenSet] at this
  cases hl : lastValue n ds with
  | some v =>
    refine .inr ?_
    have hm := List.mem_map_of_mem (f := (·.1)) (Pkg14ElementDirectives03.lastValue_mem hl)
    rw [Pkg14ElementDirectives03.startTag_names h1] at hm
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
    exact List.mem_filterMap.mpr ⟨i, (List.mem_filter.mp hi).1, he⟩
  | none =>
    rw [hl] at this
    rcases this with ⟨t, rfl, ht⟩ | h
    · exact .inl ht
    · cases h

/-! ## The style -/

/-- Whether a start tag has a style that is computed (renderer.attr.style): a `style:` directive, a `style`
    attribute with an expression tag, or a spread property `style`. -/
def Styled (dyn : Bool) (sc : EScope V) (its : List AttrItem) : Prop :=
  its.any (isDir .style) = true ∨ its.any isDynStyle = true ∨
    ∃ sp, rawVals x.base (spreadMode dyn its) sc (its.filter isSpread) = .ok sp ∧ sp.any (·.1 == "style") = true

/-- **The style is one String of the declarations of StyleDeclarations, or no attribute**
    (renderer.attr.style): for the base `b` and the directives `ds` that a DOM element with the same start
    tag has (`startTag`), with a `style:` directive the attribute `style` is the String of the declarations
    `declarations b ds` (sec-styledeclarations), each as `name: value` with its priority, and there is none
    when the list is empty; without one it is the base, unless this has no declarations. In that case
    there is no attribute, or, with `keepStyle`, the implementation keeps the base String. -/
theorem style_value (L : Law x) {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items) (hs : Styled x dyn sc its) :
    ∃ b ds, Pkg14ElementDirectives04.startTag x.sty x.base.C dyn (vals sc) (its.filter isStyleItem) = .ok (b, ds) ∧
      (its.any (isDir .style) = true → want x.base items "style" =
        if declarations x.sty.css b ds = [] then none
        else some (x.base.C.ofString (declText (declarations x.sty.css b ds)))) ∧
      (its.any (isDir .style) = false → want x.base items "style" =
        if declarations x.sty.css b [] = [] ∧ x.keepStyle = false then none else b.map x.base.C.ofString) := by
  obtain ⟨items0, raw, sp, c, s, h0, hr, hsp, _, hst, _, _, hg⟩ := items_get x h
  unfold styleX at hst
  rw [ite_eq_left (by
    rcases hs with hs | hs | ⟨sp', h1, hs⟩
    · simp [hs]
    · simp [hs]
    · rw [hsp] at h1; cases h1; simp [hs])] at hst
  obtain ⟨u, h1, hst⟩ := E.bind_ok hst
  cases E.pure_ok hst
  refine ⟨u.1, u.2, h1, fun hd => ?_, fun hd => ?_⟩ <;> rw [want_opt x L hg] <;> unfold styleOut <;> rw [hd]
  · simp only [ite_true, styleText, List.isEmpty_iff]
    split <;> rfl
  · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true']
    split <;> rfl

/-- **The style is that of a DOM element** (renderer.attr.style): when an element of the DOM model with the
    same start tag is mounted or updated in the same scope, from any earlier state, each property of its
    inline style has the value that wins among the declarations of the String. -/
theorem style_as_dom (HL : Pkg14ElementDirectives04.StyleLaws x.sty x.base.C) {dyn : Bool} {sc : EScope V}
    {its : List AttrItem} {b : Option String} {ds : List (String × Option String × Bool)}
    (hb : Pkg14ElementDirectives04.startTag x.sty x.base.C dyn (vals sc) (its.filter isStyleItem) = .ok (b, ds))
    (hT : (Pkg14ElementDirectives04.cssNames its).Nodup) {st st' : Pkg14ElementDirectives04.ElSt V}
    (hw : Pkg14ElementDirectives04.Was x.sty its st)
    (he : Pkg14ElementDirectives04.elStep x.sty x.base.C dyn (vals sc) its st = .ok st') (n : String) :
    st'.sty.get n = winner n none ((declarations x.sty.css b ds).filter x.sty.css.keeps) := by
  obtain ⟨b', ds', h1, hg⟩ := Pkg14ElementDirectives04.elStep_now HL hT hw he
  rw [style_items h1] at hb
  cases hb
  exact hg.props n

/-- **A `style:` directive in the declarations** (renderer.attr.style, sec-styledeclarations): one whose value is
    not absent gives its declaration, and no declaration of the base for its property is left. -/
theorem style_directive (css : Pkg14ElementDirectives04.Css) (b : Option String)
    (ds : List (String × Option String × Bool)) {n : String} {v : Option String} {i : Bool} (hd : (n, v, i) ∈ ds) :
    (∀ s, v = some s → (n, s, i) ∈ declarations css b ds) ∧
      ∀ d ∈ declarations css b ds, d.1 = n → ∃ s, (n, some s, d.2.2) ∈ ds ∧ d.2.1 = s := by
  constructor
  · rintro s rfl
    unfold declarations Pkg14ElementDirectives04.dirDecls
    cases i with
    | false => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hd, rfl⟩))
    | true => exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hd, rfl⟩)
  · intro d hm hn
    unfold declarations Pkg14ElementDirectives04.dirDecls at hm
    have dir : ∀ {imp : Bool}, d ∈ ds.filterMap (fun (n, v, i) => if i == imp then v.map (fun v => (n, v, imp)) else none) →
        ∃ s, (n, some s, d.2.2) ∈ ds ∧ d.2.1 = s := by
      intro imp hm
      obtain ⟨⟨m, w, j⟩, h1, h2⟩ := List.mem_filterMap.mp hm
      dsimp only at h2
      split at h2
      · rename_i hj
        cases w with
        | none => cases h2
        | some w =>
          cases h2
          simp only [beq_iff_eq] at hj; subst hj
          dsimp only at hn; subst hn
          exact ⟨w, h1, rfl⟩
      · cases h2
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · have := (List.mem_filter.mp hm).2
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        exact absurd (hn ▸ List.mem_map_of_mem (f := (·.1)) hd) this
      · exact dir hm
    · exact dir hm

/-! ## Spread attributes -/

/-- Whether a key of the merged object is set as an attribute (renderer.attr.spread): it does not begin with
    `$$`; its first two code points are not `on` (an event handler, event.spread.handler); and, if it is
    longer than two code points, they are no other case variant of `on`. -/
def keyX (k : String) : Bool := keyOK k && k != "on"

/-- **The keys that are attributes** (renderer.attr.spread). -/
theorem keyX_iff (k : String) : keyX k = true ↔ k.startsWith "$$" = false ∧ ¬ (k.startsWith "on" = true ∧ 2 < k.length) ∧
    k ≠ "on" ∧ ¬ (2 < k.length ∧ Markup.otherCaseOn k = true) := by
  simp only [keyX, keyOK, Unify.Spread.otherOnKey, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    Bool.and_eq_false_imp, decide_eq_true_eq, gt_iff_lt, not_and, decide_eq_false_iff_not, Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h4, h3⟩
  · rintro ⟨h1, h2, h4, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- **Each property of the merged object is the attribute with its name and its value as it is**
    (renderer.attr.spread): on an element with a spread attribute or a `svelte:element`, `raw` are the
    attributes and the spread properties in source order (`rawVals`); for each key other than `class` and
    `style` the item is the last value for the key (sec-applyspreadattributes step 2), unless the key is
    ignored; a property that is absent has no item. `autofocus` is set by its own rule
    (sec-applyspreadattributes step 6.f) when `autofocusRm`. -/
theorem spread_value {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items) (hm : spreadMode dyn its = true) :
    ∃ raw, rawVals x.base true sc its = .ok raw ∧ ∀ k, k ≠ "class" → k ≠ "style" →
      (k = "autofocus" → x.base.autofocusRm = false) →
      oget items k = if keyX k then lastOf raw k else none := by
  obtain ⟨items0, raw, _, _, _, h0, hr, _, _, _, hg, _⟩ := items_get x h
  rw [hm] at hr hg
  refine ⟨raw, hr, fun k hc hs ha => ?_⟩
  rw [hg k hc hs]
  obtain ⟨raw', sp, c, s, g1, _, g3, g4, g5⟩ := elem_parts x.base h0
  rw [hm] at g1 g5
  rw [hr] at g1; cases g1
  have hl : lastOf (raw ++ (c ++ s)) k = lastOf raw k := by
    rw [last_append, last_none]
    · rfl
    · intro hm
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp | hp
      · exact hc (he ▸ classItem_key x.base g3 p hp)
      · exact hs (he ▸ styleItem_key x.base g4 p hp)
  rw [g5, hl]
  by_cases hon : k = "on"
  · subst hon; simp [keyX]
  · simp only [hon, and_false, ite_false, ite_true, keyX, bne_iff_ne, ne_eq, not_false_eq_true, Bool.and_eq_true, and_true]
    split
    · cases hv : lastOf raw k with
      | none => rfl
      | some v =>
        simp only [Option.map_some, fixAuto]
        by_cases hk : k = "autofocus"
        · rw [ha hk]; simp
        · simp [hk]
    · rfl

/-- **A key that is ignored is never an attribute** (renderer.attr.spread), whether it comes from a spread
    object or from an attribute of the element, and whatever its value. -/
theorem spread_ignored {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items) (hm : spreadMode dyn its = true)
    {k : String} (hk : keyX k = false) : oget items k = none := by
  have hne : ∀ {j : String}, keyX j = true → k ≠ j := by rintro j hj rfl; rw [hk] at hj; cases hj
  obtain ⟨raw, _, hv⟩ := spread_value x h hm
  rw [hv k (hne (by decide +kernel)) (hne (by decide +kernel)) (fun e => absurd e (hne (by decide +kernel))), hk]
  rfl

end SvelteElements.Pkg22CustomRenderers04
