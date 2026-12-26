/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: the requirements on the early errors
  of the `use:`, `class:` and `style:` directives and of attach tags, one theorem per requirement
  and directive kind, from the complete statement `mem_check_iff` of
  `Pkg14ElementDirectives01.lean`.

  Each theorem speaks about one item of the start tag of an element that occurs at any depth of the
  template. `check` reports a code at a span, so the "only if" halves need that two items do not
  have the same span (`DistinctItems`, package 15-components-02, which holds for every source
  text); the "if" halves (`..._rejected`) have no such hypothesis.
-/
import SvelteStatic.Pkg14ElementDirectives01
import SvelteStatic.UnifiedModule

namespace SvelteStatic.Pkg14ElementDirectives01

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate ComponentLike DistinctItems itemSpan Unparenthesized
  otherDirective_iff component_directive_invalid component_attach_sequence element_attach_allowed)

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- The kinds of directive of this package: `use:`, `class:` and `style:` (sec-use-directive,
    sec-class-directive, sec-style-directive). -/
def ElementDirective (k : DirectiveKind) : Prop := k = .use ∨ k = .class_ ∨ k = .style

/-- No start tag of a `script` or `style` element of the component, nor of a `svelte:options`
    element, has an item with the span of `i` (as in every abstract syntax that comes from a source
    text, where the items of start tags are at different positions, sec-attributes-syntax). -/
def NotAtTopLevelTag (i : AttrItem) : Prop :=
  (∀ e ∈ c.options, ∀ i' ∈ e.attributes, itemSpan i' ≠ itemSpan i) ∧
  ∀ as ∈ c.scripts.map (·.attributes) ++ c.styles.map (·.attributes), ∀ a ∈ as, a.span ≠ itemSpan i

/-! ## use.name.missing, class.name.missing, style.name.missing -/

/-- **use.name.missing, class.name.missing, style.name.missing**, the error half: a directive (of
    any kind) with an empty name is rejected with `directive_missing_name`. -/
theorem missing_name {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hn : d.name = "") :
    diag .directive_missing_name d.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr (.item he (.name hd hn))

/-- **use.name.missing, class.name.missing, style.name.missing**: `check` reports
    `directive_missing_name` for a directive exactly when its name is empty; the kind, the
    modifiers and the value do not matter. -/
theorem missing_name_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (ht : NotAtTopLevelTag c (.directive d)) :
    diag .directive_missing_name d.span ∈ check syn st o c ↔ d.name = "" := by
  refine ⟨fun h => ?_, missing_name syn st o c he hd⟩
  have h := (mem_check_iff syn st o c _ rfl).mp h
  generalize hdg : diag Code.directive_missing_name d.span = dg at h
  cases h with
  | item he' h =>
    cases h with
    | name hd' hn =>
      obtain ⟨-, h⟩ := hdi _ e he' he _ hd' _ hd (congrArg Diagnostic.span hdg).symm
      cases h; exact hn
    | _ => cases hdg
  | optionName he' hd' _ => exact (ht.1 _ he' _ hd' (congrArg Diagnostic.span hdg).symm).elim
  | _ => cases hdg

/-! ## use.value.invalid, class.value.invalid -/

theorem invalidValue_iff {d : Directive} (hk : d.kind = .use ∨ d.kind = .class_) :
    Ctx.invalidDirectiveValue d = true ↔ ∃ v, d.value = some v ∧ ¬ SingleExpression v := by
  unfold Ctx.invalidDirectiveValue
  cases hv : d.value with
  | none => simp
  | some v => rcases hk with h | h <;> simp only [h, isNone_iff_notSingle] <;> simp

/-- **use.value.invalid, class.value.invalid**, the error half. -/
theorem invalid_value {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .use ∨ d.kind = .class_) {v : AttrValue}
    (hv : d.value = some v) (hs : ¬ SingleExpression v) :
    diag .directive_invalid_value d.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr (.item he (.value hd ((invalidValue_iff hk).mpr ⟨v, hv, hs⟩)))

/-- **use.value.invalid, class.value.invalid**: `check` reports `directive_invalid_value` for a
    `use:` or `class:` directive exactly when it has a value that is not a single expression value;
    `notSingle_iff` says that this is a value with a text chunk or with more than one chunk. -/
theorem invalid_value_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (ht : NotAtTopLevelTag c (.directive d))
    (hk : d.kind = .use ∨ d.kind = .class_) :
    diag .directive_invalid_value d.span ∈ check syn st o c ↔
      ∃ v, d.value = some v ∧ ¬ SingleExpression v := by
  refine ⟨fun h => ?_, fun ⟨v, hv, hs⟩ => invalid_value syn st o c he hd hk hv hs⟩
  have h := (mem_check_iff syn st o c _ rfl).mp h
  generalize hdg : diag Code.directive_invalid_value d.span = dg at h
  cases h with
  | item he' h =>
    cases h with
    | value hd' hn =>
      obtain ⟨-, h⟩ := hdi _ e he' he _ hd' _ hd (congrArg Diagnostic.span hdg).symm
      cases h; exact (invalidValue_iff hk).mp hn
    | _ => cases hdg
  | optionValue he' hd' _ => exact (ht.1 _ he' _ hd' (congrArg Diagnostic.span hdg).symm).elim
  | _ => cases hdg

/-! ## use.component, class.component, style.component -/

/-- **use.component, class.component, style.component**, the error half: a `use:`, `class:` or
    `style:` directive on a component element, `svelte:component` or `svelte:self` is rejected
    with `component_invalid_directive`. -/
theorem on_component {e : Element} (he : InTemplate c e) (hc : ComponentLike e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : ElementDirective d.kind) :
    diag .component_invalid_directive d.span ∈ check syn st o c :=
  (component_directive_invalid syn st o c d.span).mpr ⟨e, he, hc, d, hd,
    by rcases hk with h | h | h <;> rw [h] <;> exact ⟨by decide, by decide, by decide⟩, rfl⟩

/-- **use.component, class.component, style.component**: `check` reports
    `component_invalid_directive` for such a directive exactly when its host is a component element,
    `svelte:component` or `svelte:self`. -/
theorem on_component_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : ElementDirective d.kind) :
    diag .component_invalid_directive d.span ∈ check syn st o c ↔ ComponentLike e := by
  refine ⟨fun h => ?_, fun hc => on_component syn st o c he hc hd hk⟩
  obtain ⟨e', he', hc, d', hd', -, hs⟩ := (component_directive_invalid syn st o c d.span).mp h
  obtain ⟨rfl, -⟩ := hdi e' e he' he _ hd' _ hd hs
  exact hc

/-! ## style.modifier.invalid -/

/-- **style.modifier.invalid**, the error half. -/
theorem style_modifier {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .style)
    (hm : d.modifiers.length > 1 ∨ ∃ m ∈ d.modifiers, m ≠ "important") :
    diag .style_directive_invalid_modifier d.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr (.item he (.modifier hd hk hm))

/-- **style.modifier.invalid**: `check` reports `style_directive_invalid_modifier` for a `style:`
    directive exactly when its modifiers are neither none nor the single modifier `important`. -/
theorem style_modifier_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .style) :
    diag .style_directive_invalid_modifier d.span ∈ check syn st o c ↔
      ¬ (d.modifiers = [] ∨ d.modifiers = ["important"]) := by
  rw [← badStyleModifiers_iff]
  refine ⟨fun h => ?_, style_modifier syn st o c he hd hk⟩
  have h := (mem_check_iff syn st o c _ rfl).mp h
  generalize hdg : diag Code.style_directive_invalid_modifier d.span = dg at h
  cases h with
  | item he' h =>
    cases h with
    | modifier hd' _ hn =>
      obtain ⟨-, h⟩ := hdi _ e he' he _ hd' _ hd (congrArg Diagnostic.span hdg).symm
      cases h; exact hn
    | _ => cases hdg
  | _ => cases hdg

/-! ## style.duplicate -/

/-- **style.duplicate**, the error half: the later of two `style:` directives of one start tag with
    the same name other than `this` is rejected with `attribute_duplicate`. There is no hypothesis on the
    modifiers and on the values (or their absence), which therefore do not matter. -/
theorem style_duplicate {e : Element} (he : InTemplate c e) {l r : List AttrItem}
    {d d' : Directive} (hs : e.attributes = l ++ .directive d :: r) (hd' : .directive d' ∈ l)
    (hk : d.kind = .style) (hk' : d'.kind = .style) (hn : d'.name = d.name) (ht : d.name ≠ "this") :
    diag .attribute_duplicate d.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr
    (.duplicate (i := .directive d) (.inl he) ⟨l, r, hs, _, hd', .style hk' hk hn (hn ▸ ht)⟩)

/-- **attr.duplicate, style.duplicate**, both directions: `check` reports `attribute_duplicate`
    for an item of a start tag exactly when an item before it in the same start tag has its name
    (`SameKey`). -/
theorem duplicate_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {i : AttrItem}
    (hi : i ∈ e.attributes) (ht : NotAtTopLevelTag c i) :
    diag .attribute_duplicate (itemSpan i) ∈ check syn st o c ↔ Repeats e i := by
  refine ⟨fun h => ?_, fun h => (mem_check_iff syn st o c _ rfl).mpr (.duplicate (.inl he) h)⟩
  have h := (mem_check_iff syn st o c _ rfl).mp h
  generalize hdg : diag Code.attribute_duplicate (itemSpan i) = dg at h
  cases h with
  | item he' h => cases h <;> cases hdg
  | duplicate he' hr =>
    have hsp := congrArg Diagnostic.span hdg
    obtain ⟨l, r, hs, hx⟩ := hr
    have hmem := hs ▸ List.mem_append_right l (List.mem_cons_self (a := _) (l := r))
    rcases he' with he' | he'
    · obtain ⟨rfl, rfl⟩ := hdi _ e he' he _ hmem _ hi hsp.symm
      exact ⟨l, r, hs, hx⟩
    · exact (ht.1 _ he' _ hmem hsp.symm).elim
  | static hr =>
    have hsp := congrArg Diagnostic.span hdg
    obtain ⟨as, has, l, a, r, hs, rfl, _⟩ := hr
    exact (ht.2 as has a (hs ▸ List.mem_append_right l List.mem_cons_self) hsp.symm).elim
  | _ => cases hdg

/-- **style.duplicate**: `check` reports `attribute_duplicate` for a `style:` directive exactly
    when a `style:` directive before it in the same start tag has the same name and the name is not `this`. Names are Strings,
    so the comparison is case-sensitive, and nothing else of the two directives is compared; no
    other kind of item, in particular not the `style` attribute, conflicts with it. -/
theorem style_duplicate_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .style)
    (ht : NotAtTopLevelTag c (.directive d)) :
    diag .attribute_duplicate d.span ∈ check syn st o c ↔
      ∃ l r, e.attributes = l ++ .directive d :: r ∧
        ∃ d', .directive d' ∈ l ∧ d'.kind = .style ∧ d'.name = d.name ∧ d.name ≠ "this" := by
  rw [show d.span = itemSpan (.directive d) from rfl, duplicate_iff syn st o c hdi he hd ht]
  constructor
  · rintro ⟨l, r, hs, i', hi', hk'⟩
    cases hk' with
    | plain _ h =>
      obtain ⟨_, ⟨_, h, _⟩ | ⟨_, h, hb, _⟩⟩ := h
      · cases h
      · cases h; rw [hk] at hb; cases hb
    | class_ _ h _ _ => rw [hk] at h; cases h
    | style h1 _ hn hthis => exact ⟨l, r, hs, _, hi', h1, hn, hn ▸ hthis⟩
  · rintro ⟨l, r, hs, d', hd', h1, hn, hthis⟩
    exact ⟨l, r, hs, _, hd', .style h1 hk hn (hn ▸ hthis)⟩

/-- **style.duplicate, case**: a start tag whose only `style:` directives have different names, for
    example names that differ only in case (`style:color` and `style:COLOR`), is not rejected for
    them. -/
theorem style_case (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .style)
    (ht : NotAtTopLevelTag c (.directive d))
    (hdiff : ∀ d', .directive d' ∈ e.attributes → d'.kind = .style → d' ≠ d → d'.name ≠ d.name)
    (honce : ∀ l r, e.attributes = l ++ .directive d :: r → .directive d ∉ l) :
    diag .attribute_duplicate d.span ∉ check syn st o c := by
  rw [style_duplicate_iff syn st o c hdi he hd hk ht]
  rintro ⟨l, r, hs, d', hd', h1, hn, _⟩
  refine hdiff d' (hs ▸ List.mem_append_left _ hd') h1 ?_ hn
  rintro rfl; exact honce l r hs hd'

/-- **style.duplicate, the last sentence**: a `style` attribute conflicts with no `style:`
    directive, in either order: it is not reported when only `style:` directives, and items other
    than attributes and `bind:` directives, come before it. (That a `style:` directive is not
    reported for a `style` attribute before it is part of `style_duplicate_iff`.) -/
theorem style_attribute_no_conflict (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {a : Attribute} (ha : .attribute a ∈ e.attributes) (ht : NotAtTopLevelTag c (.attribute a))
    (hp : ∀ i ∈ e.attributes, i ≠ .attribute a → ¬ Plain i a.name)
    (honce : ∀ l r, e.attributes = l ++ .attribute a :: r → .attribute a ∉ l) :
    diag .attribute_duplicate a.span ∉ check syn st o c := by
  rw [show a.span = itemSpan (.attribute a) from rfl, duplicate_iff syn st o c hdi he ha ht]
  rintro ⟨l, r, hs, i', hi', hk'⟩
  have hne : i' ≠ .attribute a := by rintro rfl; exact honce l r hs hi'
  cases hk' with
  | plain h h' =>
    obtain ⟨_, ⟨a', h', hn⟩ | ⟨_, h', _⟩⟩ := h'
    · cases h'; exact hp i' (hs ▸ List.mem_append_left _ hi') hne (hn ▸ h)
    · cases h'

/-- A `style:` directive is not a plain item, whatever its name is (the hypothesis `hp` of
    `style_attribute_no_conflict`). -/
theorem not_plain_style {d : Directive} (hk : d.kind = .style) (n : String) :
    ¬ Plain (.directive d) n := by
  rintro ⟨_, ⟨_, h, _⟩ | ⟨_, h, hb, _⟩⟩
  · cases h
  · cases h; rw [hk] at hb; cases hb

/-! ## use.await, attach.await -/

/-- **use.await, attach.await**, the error half, with `experimental.async`: the parameter expression
    of a `use:` directive, or an attachment expression (on an element or on a component), that
    contains an `await` outside nested functions is rejected with `illegal_await_expression`. -/
theorem illegal_await (ho : o.experimentalAsync = true) {e : Element} (he : InTemplate c e)
    {i : AttrItem} (hi : i ∈ e.attributes) {ex : Js} (hp : AwaitPosition i ex)
    (ha : syn.topLevelAwait ex = true) :
    diag .illegal_await_expression ex.span ∈ check syn st o c :=
  (mem_check_iff syn st o c _ rfl).mpr (.await ho he hi hp ha)

/-- The parameter expression of a `use:` directive is in an await position (use.await). -/
theorem use_position {d : Directive} (hk : d.kind = .use) {v : AttrValue} {ex : Js}
    (hv : d.value = some v) (hx : v.singleExpression? = some ex) :
    AwaitPosition (.directive d) ex := by
  refine .inr ⟨d, v, rfl, .inl hk, hv, ?_⟩
  obtain ⟨sp, h⟩ := (singleExpression_iff v ex).mp hx
  cases v with
  | boolean => cases h
  | expression e s p => cases h; exact List.mem_singleton.mpr rfl
  | chunks q cs =>
    simp only [AttrValue.chunkList] at h; subst h
    exact List.mem_filterMap.mpr ⟨.expression ex sp, List.mem_singleton.mpr rfl, rfl⟩

/-- `ex` is the only expression at its span in the positions where `await` is forbidden, and no
    function binding is at its span (as in every abstract syntax that comes from a source text:
    different expressions of start tags are at different positions)
    (use.await, attach.await). -/
def OnlyAt (ex : Js) : Prop :=
  (∀ e, InTemplate c e → ∀ i ∈ e.attributes, ∀ ex', AwaitPosition i ex' → ex'.span = ex.span →
    ex' = ex) ∧
  ∀ e, InTemplate c e → ∀ i ∈ e.attributes, ¬ ArrowAwait syn st i ex.span

/-- **use.await, attach.await**, both directions: `check` reports `illegal_await_expression` for
    such an expression exactly when the option `experimental.async` is set and the expression
    contains an `await` outside nested functions. -/
theorem illegal_await_iff {e : Element} (he : InTemplate c e) {i : AttrItem}
    (hi : i ∈ e.attributes) {ex : Js} (hp : AwaitPosition i ex) (h1 : OnlyAt syn st c ex) :
    diag .illegal_await_expression ex.span ∈ check syn st o c ↔
      o.experimentalAsync = true ∧ syn.topLevelAwait ex = true := by
  refine ⟨fun h => ?_, fun ⟨ho, ha⟩ => illegal_await syn st o c ho he hi hp ha⟩
  have h := (mem_check_iff syn st o c _ rfl).mp h
  generalize hdg : diag Code.illegal_await_expression ex.span = dg at h
  cases h with
  | item he' h => cases h <;> cases hdg
  | @await _ _ ex' ho he' hi' hp' ha =>
    have : ex' = ex := h1.1 _ he' _ hi' _ hp' (congrArg Diagnostic.span hdg).symm
    exact ⟨ho, this ▸ ha⟩
  | @arrow _ _ sp ho he' hi' ha =>
    have hsp : ex.span = sp := congrArg Diagnostic.span hdg
    exact (h1.2 _ he' _ hi' (hsp ▸ ha)).elim
  | _ => cases hdg

/-- **use.await, attach.await, the remark**: without `experimental.async` such an expression is
    rejected with `experimental_async` (sec-async-enabling). -/
theorem await_disabled (ho : o.experimentalAsync = false) {e : Element} (he : InTemplate c e)
    {i : AttrItem} (hi : i ∈ e.attributes) {ex : Js} (hp : AwaitPosition i ex)
    (ha : syn.topLevelAwait ex = true) : diag .experimental_async ex.span ∈ check syn st o c := by
  obtain ⟨f, hf, hpl, rfl, hr⟩ := (mem_forbidden_frags st c ex).mpr ⟨e, he, i, hi, hp⟩
  refine mem_check_of_base ?_ rfl
  have : diag .experimental_async f.js.span ∈ (mkCtx syn st o c).checkAwait := by
    unfold Ctx.checkAwait
    dsimp only
    rw [ite_eq_left (by simp [mkCtx, ho])]
    refine List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, rfl⟩)), rfl⟩
    rw [Bool.and_eq_true]; refine ⟨?_, ha⟩
    rw [hpl]
    rcases hr with hr | ⟨k, n, hr, _⟩ <;> rw [hr] <;> rfl
  simp [Ctx.base, this]

/-- The answers about `await` computed from the ECMAScript syntax trees of the expressions
    (`trees`, sec-annex-d-static-es): an expression contains an `await` outside nested functions
    when a tree of it has a suspending `await` (`Unified.susp`). The subcommand `element-directives`
    runs `check` with these answers. -/
def withTrees (trees : Js → List Es.Es) : JsSyntax :=
  { syn with topLevelAwait := fun ex => (trees ex).any (fun t => !(Unified.susp t).isEmpty) }

/-- With the answers from the trees, `topLevelAwait` is the condition of use.await and attach.await:
    an `await` expression occurs in the tree and no function node contains it
    (`Unified.AwaitIn`, defined on the constructors of the syntax tree). -/
theorem withTrees_await (trees : Js → List Es.Es) (ex : Js) :
    (withTrees syn trees).topLevelAwait ex = true ↔ ∃ t ∈ trees ex, ∃ s, Unified.AwaitIn t s := by
  simp only [withTrees, List.any_eq_true]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  constructor
  · intro h
    have hne : Unified.susp t ≠ [] := by intro h0; rw [h0] at h; cases h
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨s, (Unified.mem_susp_iff t s).mp hs⟩
  · rintro ⟨s, hs⟩
    have hm := (Unified.mem_susp_iff t s).mpr hs
    cases hc : Unified.susp t with
    | nil => rw [hc] at hm; cases hm
    | cons _ _ => rfl

/-- **use.await**: for the parameter expression of a `use:` directive, on the function that the
    subcommand `element-directives` runs: with `experimental.async` the error is
    `illegal_await_expression`, exactly when the expression contains an `await` expression that is
    not inside a nested function. -/
theorem use_await (trees : Js → List Es.Es) (ho : o.experimentalAsync = true) {e : Element}
    (he : InTemplate c e) {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .use)
    {v : AttrValue} {ex : Js} (hv : d.value = some v) (hx : v.singleExpression? = some ex)
    (h1 : OnlyAt (withTrees syn trees) st c ex) :
    diag .illegal_await_expression ex.span ∈ check (withTrees syn trees) st o c ↔
      ∃ t ∈ trees ex, ∃ s, Unified.AwaitIn t s := by
  rw [illegal_await_iff _ st o c he hd (use_position hk hv hx) h1, withTrees_await]
  simp [ho]

/-- **attach.await**: as `use_await`, for an attachment expression; the host is any element, so an
    element or a component. -/
theorem attach_await (trees : Js → List Es.Es) (ho : o.experimentalAsync = true) {e : Element}
    (he : InTemplate c e) {ex : Js} {sp : Span} (hd : .attach ex sp ∈ e.attributes)
    (h1 : OnlyAt (withTrees syn trees) st c ex) :
    diag .illegal_await_expression ex.span ∈ check (withTrees syn trees) st o c ↔
      ∃ t ∈ trees ex, ∃ s, Unified.AwaitIn t s := by
  rw [illegal_await_iff _ st o c he hd (.inl ⟨sp, rfl⟩) h1, withTrees_await]
  simp [ho]

/-! ## Sequence expressions -/

/-- **attach.component.sequence**: in runes mode and in legacy mode (there is no hypothesis on the
    mode), `check` reports `attribute_invalid_sequence_expression` for an attach tag on a component
    element, `svelte:component` or `svelte:self` exactly when its expression is an unparenthesized
    sequence expression; the shape of a parenthesized one is `paren`, so it is allowed. -/
theorem attach_component_sequence (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    (hc : ComponentLike e) {ex : Js} {sp : Span} (ha : .attach ex sp ∈ e.attributes) :
    diag .attribute_invalid_sequence_expression sp ∈ check syn st o c ↔
      ∃ ops, syn.shape ex = .sequence ops :=
  component_attach_sequence syn st o c hdi e he hc ex sp ha

/-- **attach.component.sequence, the last sentence**. -/
theorem attach_component_paren (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    (hc : ComponentLike e) {ex inner : Js} {sp : Span} (ha : .attach ex sp ∈ e.attributes)
    (hp : syn.shape ex = .paren inner) :
    diag .attribute_invalid_sequence_expression sp ∉ check syn st o c := by
  rw [attach_component_sequence syn st o c hdi he hc ha, hp]
  rintro ⟨_, h⟩; cases h

/-- **attach.element.sequence**, acceptance: no attach tag on an element that is not a component
    is rejected for a sequence expression, whatever its expression is. The value is
    `SvelteRender.Pkg14ElementDirectives01.attach_sequence`. -/
theorem attach_sequence_accepted (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    (hc : ¬ ComponentLike e) {ex : Js} {sp : Span} (ha : .attach ex sp ∈ e.attributes) :
    diag .attribute_invalid_sequence_expression sp ∉ check syn st o c :=
  element_attach_allowed syn st o c hdi e he hc ex sp ha

/-- **use.sequence, class.sequence, style.sequence**, acceptance: `check` reports neither
    `attribute_invalid_sequence_expression` nor `directive_invalid_value` for a directive whose
    value is a single expression, whatever the expression is, in both modes. The value is in
    `SvelteRender/Pkg14ElementDirectives01.lean`. -/
theorem directive_sequence_accepted (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (ht : NotAtTopLevelTag c (.directive d))
    (hk : ElementDirective d.kind) {v : AttrValue} (hv : d.value = some v) (hs : SingleExpression v) :
    diag .attribute_invalid_sequence_expression d.span ∉ check syn st o c ∧
      diag .directive_invalid_value d.span ∉ check syn st o c := by
  constructor
  · rw [Pkg15Components02.mem_check_iff syn st o c _ rfl]
    have inv : ∀ r e', InTemplate c e' → ¬ Pkg15Components02.Reported syn r e'
        (diag .attribute_invalid_sequence_expression d.span) := by
      intro r e' he' h
      generalize hdg : diag Code.attribute_invalid_sequence_expression d.span = dg at h
      cases h with
      | sequence _ _ ha' _ _ =>
        obtain ⟨-, h⟩ := hdi e' e he' he _ ha' _ hd (congrArg Diagnostic.span hdg).symm
        cases h
      | attach _ ha' _ =>
        obtain ⟨-, h⟩ := hdi e' e he' he _ ha' _ hd (congrArg Diagnostic.span hdg).symm
        cases h
      | _ => cases hdg
    rintro (⟨e', he', h⟩ | ⟨_, _, _, e', he', h⟩) <;> exact inv _ e' he' h
  · rw [mem_check_iff syn st o c _ rfl]
    intro h
    generalize hdg : diag Code.directive_invalid_value d.span = dg at h
    cases h with
    | item he' h =>
      cases h with
      | value hd' hn =>
        obtain ⟨-, h⟩ := hdi _ e he' he _ hd' _ hd (congrArg Diagnostic.span hdg).symm
        cases h
        obtain ⟨ex, sp, hx⟩ := hs
        have hsome := (singleExpression_iff v ex).mpr ⟨sp, hx⟩
        unfold Ctx.invalidDirectiveValue at hn
        rw [hv] at hn
        rcases hk with h | h | h <;> simp only [h, hsome] at hn <;> cases hn
      | _ => cases hdg
    | optionValue he' hd' _ => exact (ht.1 _ he' _ hd' (congrArg Diagnostic.span hdg).symm).elim
    | _ => cases hdg

end SvelteStatic.Pkg14ElementDirectives01
