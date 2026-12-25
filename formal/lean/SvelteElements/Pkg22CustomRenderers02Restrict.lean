/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-02": the constructs that are rejected in
  a custom renderer component (sec-custom-renderer-early-errors), for the whole compiler model.

  * `Occurs n ns`: the node `n` is one of the nodes `ns` or is nested in one of them, at any depth.
    `occurs_iff_visits` proves that the walk of the static semantics (`fragVisits`) reaches exactly
    these nodes.
  * `Restricted c s`: the component `c` contains, at the span `s`, one of the constructs of the
    clause, one constructor for each requirement.
  * `incompatible_iff`: `checkUnifiedFull`, the function of the command `check-unified`, reports
    `incompatible_with_custom_renderer` at `s` if and only if ComponentRendererModule gives a
    renderer module and `Restricted c s`; for every component, mode, compile options and oracle.
  * One theorem for each requirement (`restrict_bind_element`, ..., `restrict_dom_components`).
-/
import SvelteElements.Pkg22CustomRenderers01ClientProofs
import SvelteElements.Pkg22CustomRenderers02Clean
import SvelteStatic.UnifiedFull
import SvelteStatic.Pkg03Scoping01Tree

namespace SvelteElements.Pkg22CustomRenderers02

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.A11y (RendererModule)
open SvelteElements.Pkg22CustomRenderers01

/-! ## The nodes of a template -/

/-- `Occurs n ns`: the node `n` is one of the nodes `ns` of a fragment, or occurs in a fragment of
    one of them: the content of an element (of any form), a branch of a block, the body of a snippet
    (`XCtx.childFragments`, sec-fragments-syntax). -/
inductive Occurs (n : Node) : List Node → Prop
  | here {ns : List Node} : n ∈ ns → Occurs n ns
  | inside {m : Node} {f ns : List Node} : m ∈ ns → f ∈ XCtx.childFragments m → Occurs n f →
      Occurs n ns

open SvelteStatic.Pkg03Scoping01 in
theorem opens_iff (st : JsStatic) (m : Node) (f : List Node) :
    (∃ fr, Opens st m fr f) ↔ f ∈ XCtx.childFragments m := by
  constructor
  · rintro ⟨fr, h⟩
    cases h with
    | element e => simp [XCtx.childFragments]
    | ifBranch b br h => simp only [XCtx.childFragments, List.mem_append, List.mem_map]
                         exact .inl ⟨br, h, rfl⟩
    | ifElse b ns h => simp [XCtx.childFragments, h]
    | eachBody b => simp [XCtx.childFragments]
    | eachElse b ns h => simp [XCtx.childFragments, h]
    | awaitPending b ns h => simp [XCtx.childFragments, h]
    | awaitThen b cl h => simp [XCtx.childFragments, h]
    | awaitCatch b cl h => simp [XCtx.childFragments, h]
    | key b => simp [XCtx.childFragments]
    | snippet b => simp [XCtx.childFragments]
  · intro h
    cases m with
    | element e =>
      simp only [XCtx.childFragments, List.mem_singleton] at h; subst h; exact ⟨_, .element e⟩
    | ifBlock b =>
      simp only [XCtx.childFragments, List.mem_append, List.mem_map, Option.mem_toList] at h
      rcases h with ⟨br, h, rfl⟩ | h
      · exact ⟨_, .ifBranch b br h⟩
      · exact ⟨_, .ifElse b f h⟩
    | eachBlock b =>
      simp only [XCtx.childFragments, List.mem_append, List.mem_singleton, Option.mem_toList] at h
      rcases h with rfl | h
      · exact ⟨_, .eachBody b⟩
      · exact ⟨_, .eachElse b f h⟩
    | awaitBlock b =>
      simp only [XCtx.childFragments, List.mem_append, List.mem_map, Option.mem_toList] at h
      rcases h with (h | ⟨cl, h, rfl⟩) | ⟨cl, h, rfl⟩
      · exact ⟨_, .awaitPending b f h⟩
      · exact ⟨_, .awaitThen b cl h⟩
      · exact ⟨_, .awaitCatch b cl h⟩
    | keyBlock b =>
      simp only [XCtx.childFragments, List.mem_singleton] at h; subst h; exact ⟨_, .key b⟩
    | snippetBlock b =>
      simp only [XCtx.childFragments, List.mem_singleton] at h; subst h; exact ⟨_, .snippet b⟩
    | _ => simp [XCtx.childFragments] at h

open SvelteStatic.Pkg03Scoping01 in
theorem occurs_of_below {st : JsStatic} {F G : Scoped} (h : Below st F G) {n : Node}
    (hn : n ∈ G.nodes) : Occurs n F.nodes := by
  induction h with
  | refl => exact .here hn
  | step hc _ ih =>
    obtain ⟨m, hm, fr, ns, ho, rfl⟩ := hc
    exact .inside hm ((opens_iff st m ns).mp ⟨fr, ho⟩) (ih hn)

open SvelteStatic.Pkg03Scoping01 in
theorem below_of_occurs {st : JsStatic} {n : Node} {ns : List Node} (h : Occurs n ns) :
    ∀ env : Env, ∃ G, Below st ⟨env, ns⟩ G ∧ n ∈ G.nodes := by
  induction h with
  | here h => exact fun env => ⟨_, .refl _, h⟩
  | @inside m f ns hm hf _ ih =>
    intro env
    obtain ⟨fr, ho⟩ := (opens_iff st m f).mpr hf
    obtain ⟨G, hG, hn⟩ := ih (fr :: env)
    exact ⟨G, .step ⟨m, hm, fr, f, ho, rfl⟩ hG, hn⟩

/-- **The walk of the static semantics reaches exactly the nodes of the template**
    (sec-fragments-syntax, sec-scope-tree): a node is in a visited fragment if and only if it occurs
    in the template at some depth. -/
theorem occurs_iff_visits (st : JsStatic) (c : Component) (n : Node) :
    (∃ v ∈ fragVisits st c, n ∈ v.nodes) ↔ Occurs n c.fragment := by
  constructor
  · rintro ⟨v, hv, hn⟩
    exact occurs_of_below ((SvelteStatic.Pkg03Scoping01.fragVisits_iff st c _).mp ⟨v, hv, rfl⟩) hn
  · intro h
    obtain ⟨G, hG, hn⟩ := below_of_occurs (st := st) h (rootEnv st c)
    obtain ⟨v, hv, rfl⟩ := (SvelteStatic.Pkg03Scoping01.fragVisits_iff st c G).mpr hG
    exact ⟨v, hv, hn⟩

/-! ## The restricted constructs -/

/-- **The constructs that a custom renderer component may not contain**
    (sec-custom-renderer-early-errors), at the span at which the error is reported:
    * `bindElement` (renderer.restrict.bind-element): a `bind:` directive, whatever its name (so also
      `bind:this`), on a regular element or on `<svelte:element>`;
    * `transition` (renderer.restrict.transition): a `transition:`, `in:` or `out:` directive;
    * `animate` (renderer.restrict.animate): an `animate:` directive;
    * `on` (renderer.restrict.on-directive): an `on:` directive;
    * `special` (renderer.restrict.special-elements): a `<svelte:head>`, `<svelte:window>`,
      `<svelte:document>` or `<svelte:body>` element;
    * `cssAttribute` (renderer.restrict.css-injected): a `css` attribute on `<svelte:options>`;
    * `html` (html-tag.custom-renderer): an HTML tag. -/
inductive Restricted (c : Component) : Span → Prop
  | bindElement {e : Element} {d : Directive} : Occurs (.element e) c.fragment →
      e.form = .regular ∨ e.form = .special .element → AttrItem.directive d ∈ e.attributes →
      d.kind = .bind → Restricted c d.span
  | transition {e : Element} {d : Directive} : Occurs (.element e) c.fragment →
      AttrItem.directive d ∈ e.attributes → d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out →
      Restricted c d.span
  | animate {e : Element} {d : Directive} : Occurs (.element e) c.fragment →
      AttrItem.directive d ∈ e.attributes → d.kind = .animate → Restricted c d.span
  | on {e : Element} {d : Directive} : Occurs (.element e) c.fragment →
      AttrItem.directive d ∈ e.attributes → d.kind = .on → Restricted c d.span
  | special {e : Element} : Occurs (.element e) c.fragment →
      e.form = .special .head ∨ e.form = .special .window ∨ e.form = .special .document ∨
        e.form = .special .body → Restricted c e.span
  | cssAttribute {a : Attribute} : optAttr c "css" = some a → Restricted c a.span
  | html {t : HtmlTag} : Occurs (.htmlTag t) c.fragment → Restricted c t.span

theorem isRegularLike_iff (e : Element) :
    Ctx.isRegularLike e = true ↔ e.form = .regular ∨ e.form = .special .element := by
  unfold Ctx.isRegularLike
  generalize e.form = f
  cases f with
  | special k => cases k <;> decide
  | _ => decide

section rules
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (c : Component)

theorem ctxOf_visits : (ctxOf syn st jc co c).x.visits = fragVisits st c := rfl

/-- What `XCtx.checkCustomRenderer` reports for a custom renderer component. -/
theorem mem_checkCustomRenderer (hr : (ctxOf syn st jc co c).isCustomRenderer = true) (s : Span) :
    xdiag .incompatible_with_custom_renderer s ∈ (ctxOf syn st jc co c).checkCustomRenderer ↔
      (∃ a, optAttr c "css" = some a ∧ a.span = s) ∨
      ∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧
        (((e.form = .special .head ∨ e.form = .special .window ∨ e.form = .special .document ∨
            e.form = .special .body) ∧ e.span = s) ∨
          ∃ d, AttrItem.directive d ∈ e.attributes ∧ d.span = s ∧
            ((d.kind = .bind ∧ Ctx.isRegularLike e = true) ∨ d.kind = .transition ∨ d.kind = .in_ ∨
              d.kind = .out ∨ d.kind = .animate ∨ d.kind = .on)) := by
  unfold XCtx.checkCustomRenderer
  simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  refine or_congr ?_ ?_
  · rw [ctxOf_optionsAttr]
    cases optAttr c "css" with
    | none => simp
    | some a => simp [xdiag, eq_comm]
  · rw [ctxOf_visits, List.mem_flatMap]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨n, hn, h⟩
      split at h
      · rename_i e
        refine ⟨e, hn, ?_⟩
        rcases List.mem_append.mp h with h | h
        · left
          split at h
          all_goals first
            | (cases h; done)
            | (rename_i hf; simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, true_and] at h
               exact ⟨by simp [hf], h.symm⟩)
        · right
          obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp h
          split at h
          · rename_i d
            refine ⟨d, hit, ?_⟩
            cases hk : d.kind <;> simp [hk, xdiag] at h ⊢ <;>
              first | exact h | exact ⟨h.2, h.1⟩
          · cases h
      · cases h
    · rintro ⟨e, hn, h⟩
      refine ⟨_, hn, ?_⟩
      dsimp only
      rw [List.mem_append]
      rcases h with ⟨hf, rfl⟩ | ⟨d, hd, rfl, hk⟩
      · left
        rcases hf with hf | hf | hf | hf <;> simp [hf, xdiag]
      · right
        refine List.mem_filterMap.mpr ⟨_, hd, ?_⟩
        dsimp only
        rcases hk with ⟨hk, he⟩ | hk | hk | hk | hk | hk <;> simp [hk, xdiag]
        exact he

/-- What the rule of the HTML tag reports. -/
theorem mem_checkTags (s : Span) :
    xdiag .incompatible_with_custom_renderer s ∈ (ctxOf syn st jc co c).checkTags ↔
      (ctxOf syn st jc co c).isCustomRenderer = true ∧
        ∃ v ∈ fragVisits st c, ∃ t, Node.htmlTag t ∈ v.nodes ∧ t.span = s := by
  have no : ∀ {l : List XDiagnostic}, Clean.XClean l →
      ¬ xdiag .incompatible_with_custom_renderer s ∈ l := by
    intro l hl h; have := hl _ h; cases this
  have hrd : ∀ t, Clean.XClean ((ctxOf syn st jc co c).renderDiags t) := by
    intro t; unfold XCtx.renderDiags; xclean
  have hdd : ∀ t, Clean.XClean ((ctxOf syn st jc co c).debugDiags t) := by
    intro t; unfold XCtx.debugDiags; xclean
  unfold XCtx.checkTags
  rw [ctxOf_visits, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
      split at h
      · exact absurd h (no (hrd _))
      · exact absurd h (no (hdd _))
      · exact absurd h (no (by xclean))
      · exact absurd h (no (by xclean))
      · rename_i t
        split at h
        · rename_i hr
          simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, true_and] at h
          exact ⟨hr, v, hv, t, hn, h.symm⟩
        · cases h
      · cases h
    · exact absurd h (no (by xclean))
  · rintro ⟨hr, v, hv, t, hn, rfl⟩
    refine ⟨v, hv, List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_, hn, ?_⟩))⟩
    simp [hr]

/-- The rules together: `incompatible_with_custom_renderer` is reported exactly for the restricted
    constructs of a custom renderer component. -/
theorem mem_rules_iff (s : Span) :
    xdiag .incompatible_with_custom_renderer s ∈ (ctxOf syn st jc co c).rules ↔
      (ctxOf syn st jc co c).isCustomRenderer = true ∧ Restricted c s := by
  have no : ∀ {l : List XDiagnostic}, Clean.XClean l →
      ¬ xdiag .incompatible_with_custom_renderer s ∈ l := by
    intro l hl h; have := hl _ h; cases this
  have hcss : ¬ xdiag .incompatible_with_custom_renderer s ∈
      (ctxOf syn st jc co c).x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet) :=
    no (Clean.flatMap (fun _ => Clean.nodesDiags_clean _ _ _))
  have hopt : ¬ xdiag .incompatible_with_custom_renderer s ∈
      (ctxOf syn st jc co c).checkOptionsAttributes := by
    rw [Clean.checkOptionsAttributes_eq, List.mem_append, not_or]
    refine ⟨no (Clean.customElementDiags_clean _), ?_⟩
    unfold Clean.disabledDiags
    split
    · split <;> simp [xdiag]
    · simp
  have hsplit : xdiag .incompatible_with_custom_renderer s ∈ (ctxOf syn st jc co c).rules ↔
      xdiag .incompatible_with_custom_renderer s ∈ (ctxOf syn st jc co c).checkTags ∨
      xdiag .incompatible_with_custom_renderer s ∈ (ctxOf syn st jc co c).checkCustomRenderer := by
    unfold XCtx.rules
    simp only [List.mem_append, no (Clean.checkCompileOptions_clean _),
      hopt, no (Clean.checkCustomElementProps_clean _),
      no (Clean.checkStructure_clean _), no (Clean.checkPlacement_clean _),
      no (Clean.checkAutoClosed_clean _), no (Clean.checkElements_clean _),
      no (Clean.checkBindings_clean _), no (Clean.checkRuneUsage_clean _),
      no (Clean.checkTypeScript_clean _), no (Clean.checkBidi_clean _),
      no (Clean.checkIgnoreWords_clean _), hcss, false_or, or_false]
  rw [hsplit, mem_checkTags]
  cases hr : (ctxOf syn st jc co c).isCustomRenderer with
  | false =>
    have : (ctxOf syn st jc co c).checkCustomRenderer = [] := by
      unfold XCtx.checkCustomRenderer; simp [hr]
    simp [this]
  | true =>
    rw [mem_checkCustomRenderer syn st jc co c hr]
    simp only [true_and]
    constructor
    · rintro (⟨v, hv, t, ht, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨v, hv, e, he, h⟩)
      · exact .html ((occurs_iff_visits st c _).mp ⟨v, hv, ht⟩)
      · exact .cssAttribute ha
      · have ho := (occurs_iff_visits st c _).mp ⟨v, hv, he⟩
        rcases h with ⟨hf, rfl⟩ | ⟨d, hd, rfl, ⟨hk, hl⟩ | hk | hk | hk | hk | hk⟩
        · exact .special ho hf
        · exact .bindElement ho ((isRegularLike_iff e).mp hl) hd hk
        · exact .transition ho hd (.inl hk)
        · exact .transition ho hd (.inr (.inl hk))
        · exact .transition ho hd (.inr (.inr hk))
        · exact .animate ho hd hk
        · exact .on ho hd hk
    · have el : ∀ {e : Element} {P : Element → Prop}, Occurs (.element e) c.fragment → P e →
          ∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧ P e := by
        intro e P ho hp
        obtain ⟨v, hv, hn⟩ := (occurs_iff_visits st c _).mpr ho
        exact ⟨v, hv, e, hn, hp⟩
      intro h
      cases h with
      | bindElement ho hf hd hk =>
        exact .inr (.inr (el ho (.inr ⟨_, hd, rfl, .inl ⟨hk, (isRegularLike_iff _).mpr hf⟩⟩)))
      | transition ho hd hk =>
        refine .inr (.inr (el ho (.inr ⟨_, hd, rfl, ?_⟩)))
        rcases hk with hk | hk | hk <;> simp [hk]
      | animate ho hd hk => exact .inr (.inr (el ho (.inr ⟨_, hd, rfl, by simp [hk]⟩)))
      | on ho hd hk => exact .inr (.inr (el ho (.inr ⟨_, hd, rfl, by simp [hk]⟩)))
      | special ho hf => exact .inr (.inr (el ho (.inl ⟨hf, rfl⟩)))
      | cssAttribute ha => exact .inr (.inl ⟨_, ha, rfl⟩)
      | html ho =>
        obtain ⟨v, hv, hn⟩ := (occurs_iff_visits st c _).mpr ho
        exact .inl ⟨v, hv, _, hn, rfl⟩

/-- `mem_rules_iff` for `checkAll` as a whole. -/
theorem checkAll_incompatible_iff (filtered : List String) (s : Span) :
    xdiag .incompatible_with_custom_renderer s ∈ checkAll syn st jc co filtered c ↔
      (ctxOf syn st jc co c).isCustomRenderer = true ∧ Restricted c s := by
  rw [← mem_rules_iff]
  have hbase : ¬ xdiag .incompatible_with_custom_renderer s ∈
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have hsev : (xdiag .incompatible_with_custom_renderer s).severity = .error := rfl
  have hex : XCtx.rendererExempt (xdiag .incompatible_with_custom_renderer s).code = false := rfl
  have hs : ((Severity.error == Severity.warning) : Bool) = false := rfl
  unfold checkAll ctxOf
  dsimp only
  split <;> simp [List.mem_filter, List.mem_append, hbase, hsev, hex, hs]

end rules

/-! ## The unified check -/

/-- The compile options and the renderer option of a unified check are those of a component
    `filename` of a project with the option `o` of `experimental.customRenderer`. -/
structure Input (u : UInput) (base : List OptProp) (async : OptValue) (o : ROpt)
    (filename : String) : Prop where
  options : u.compileOptions = compileOptions base async o filename
  renderer : u.renderer = a11yOption (o.at filename)

/-- The renderer module of the component (ComponentRendererModule, sec-componentrenderermodule), or
    the compile error of the selection. -/
def moduleOf (u : UInput) (o : ROpt) (filename : String) (c : Component) :
    Except AnyCode RendererModule :=
  (rendererModuleOf (uSyn u.groups u.syntax) o filename c).2

/-- A diagnostic of `checkAll` with a code of `XCode` is a diagnostic of the unified check. -/
theorem unified_ext_iff (u : UInput) (c : Component) (k : XCode) (s : Span) :
    (⟨.ext k, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      xdiag k s ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
        u.compileOptions u.filtered c := by
  unfold checkUnifiedFull checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro ((((⟨d, hd, he⟩ | ⟨(⟨d, _, he⟩ | ⟨s, _, he⟩), _⟩) | ⟨s, _, he⟩) | ⟨d, _, he⟩) | ⟨s, _, he⟩)
    · obtain ⟨dc, ds⟩ := d
      unfold UDiag.ofX at he
      split at he
      · cases he
      · rename_i hc; cases he; cases hc; exact hd
    all_goals cases he
  · intro h
    exact .inl (.inl (.inl (.inl ⟨_, h, rfl⟩)))

section unified
variable {u : UInput} {base : List OptProp} {async : OptValue} {o : ROpt} {filename : String}
  {c : Component} {m : RendererModule}

/-- **The early errors of custom renderer components** (sec-custom-renderer-early-errors): for every
    component, mode, compile options and syntax oracle, the compiler reports
    `incompatible_with_custom_renderer` at `s` if and only if the renderer module of the component
    is a String and the component contains a restricted construct at `s`. -/
theorem incompatible_iff (hu : Input u base async o filename) (hm : moduleOf u o filename c = .ok m)
    (s : Span) :
    (⟨.ext .incompatible_with_custom_renderer, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (∃ r, m = .module r) ∧ Restricted c s := by
  rw [unified_ext_iff, checkAll_incompatible_iff, hu.options,
    isCustomRenderer_eq _ _ _ base async o filename c hm]
  cases m <;> simp [isCustom]

/-- A restricted construct is a compile error of a custom renderer component: the code is an error,
    so the compiler rejects the component. -/
theorem restricted_error (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {s : Span} (h : Restricted c s) :
    ∃ d ∈ checkUnifiedFull u c, d.code = .ext .incompatible_with_custom_renderer ∧ d.span = s ∧
      d.severity = .error :=
  ⟨_, (incompatible_iff hu hm s).mpr ⟨⟨r, rfl⟩, h⟩, rfl, rfl, rfl⟩

/-- **renderer.restrict.bind-element**: a `bind:` directive with any name (`bind:this` included) on a
    regular element or on `<svelte:element>`, anywhere in the template. -/
theorem restrict_bind_element (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {e : Element} {d : Directive}
    (ho : Occurs (.element e) c.fragment) (hf : e.form = .regular ∨ e.form = .special .element)
    (hd : AttrItem.directive d ∈ e.attributes) (hk : d.kind = .bind) :
    ∃ x ∈ checkUnifiedFull u c, x.code = .ext .incompatible_with_custom_renderer ∧
      x.span = d.span ∧ x.severity = .error :=
  restricted_error hu hm (.bindElement ho hf hd hk)

/-- **renderer.restrict.transition**: a `transition:`, `in:` or `out:` directive, on any element. -/
theorem restrict_transition (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {e : Element} {d : Directive}
    (ho : Occurs (.element e) c.fragment) (hd : AttrItem.directive d ∈ e.attributes)
    (hk : d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out) :
    ∃ x ∈ checkUnifiedFull u c, x.code = .ext .incompatible_with_custom_renderer ∧
      x.span = d.span ∧ x.severity = .error :=
  restricted_error hu hm (.transition ho hd hk)

/-- **renderer.restrict.animate**: an `animate:` directive, on any element. -/
theorem restrict_animate (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {e : Element} {d : Directive}
    (ho : Occurs (.element e) c.fragment) (hd : AttrItem.directive d ∈ e.attributes)
    (hk : d.kind = .animate) :
    ∃ x ∈ checkUnifiedFull u c, x.code = .ext .incompatible_with_custom_renderer ∧
      x.span = d.span ∧ x.severity = .error :=
  restricted_error hu hm (.animate ho hd hk)

/-- **renderer.restrict.on-directive**: an `on:` directive, on any element (a component too),
    in every component: the mode is not a hypothesis (the mode of the component is
    `(u.ctx c).mode`; `Pkg22CustomRenderers02Examples.lean` has one component of each mode). -/
theorem restrict_on_directive (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {e : Element} {d : Directive}
    (ho : Occurs (.element e) c.fragment) (hd : AttrItem.directive d ∈ e.attributes)
    (hk : d.kind = .on) :
    ∃ x ∈ checkUnifiedFull u c, x.code = .ext .incompatible_with_custom_renderer ∧
      x.span = d.span ∧ x.severity = .error :=
  restricted_error hu hm (.on ho hd hk)

/-- **renderer.restrict.special-elements**: a `<svelte:head>`, `<svelte:window>`, `<svelte:document>`
    or `<svelte:body>` element. -/
theorem restrict_special_elements (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {e : Element}
    (ho : Occurs (.element e) c.fragment)
    (hf : e.form = .special .head ∨ e.form = .special .window ∨ e.form = .special .document ∨
      e.form = .special .body) :
    ∃ x ∈ checkUnifiedFull u c, x.code = .ext .incompatible_with_custom_renderer ∧
      x.span = e.span ∧ x.severity = .error :=
  restricted_error hu hm (.special ho hf)

/-- **renderer.restrict.css-injected**, the attribute: a `css` attribute on `<svelte:options>`,
    whatever its value is. -/
theorem restrict_css_attribute (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {a : Attribute} (ha : optAttr c "css" = some a) :
    ∃ x ∈ checkUnifiedFull u c, x.code = .ext .incompatible_with_custom_renderer ∧
      x.span = a.span ∧ x.severity = .error :=
  restricted_error hu hm (.cssAttribute ha)

/-- **renderer.restrict.dom-components**: a DOM component, compiled without the feature
    (`m = .unset`) or with it (`m = .null`: the option `true`, a function that returns null, or the
    attribute `customRenderer={null}`), is never rejected with
    `incompatible_with_custom_renderer`, whatever it contains. -/
theorem restrict_dom_components (hu : Input u base async o filename)
    (hm : moduleOf u o filename c = .ok m) (hdom : m = .unset ∨ m = .null) :
    ∀ x ∈ checkUnifiedFull u c, x.code ≠ .ext .incompatible_with_custom_renderer := by
  rintro ⟨k, s⟩ hx rfl
  obtain ⟨⟨r, hr⟩, _⟩ := (incompatible_iff hu hm s).mp hx
  rcases hdom with h | h <;> rw [h] at hr <;> cases hr

end unified

end SvelteElements.Pkg22CustomRenderers02
