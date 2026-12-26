/-
  Annex D.3 (SvelteStatic), package 11-bindings-02: the requirements of
  sec-bind-directive-early-errors, one by one, as "exactly when" theorems on `check`, for every
  component, every answer of the oracles and every compile option:

  * `missing_name_iff` (bind.early.missing-name), `text_value_iff` (bind.early.text-value);
  * `duplicate_iff`, `duplicate_attribute_iff`, `duplicate_pair`, `this_repeated`, `class_style_never`,
    `class_style_after` (bind.early.duplicate);
  * `invalid_expression_iff`, `expression_iff`, `this_shorthand`, `invalid_other`
    (bind.early.expression), `arity_iff` (bind.early.function-arity), `parens_iff`
    (bind.early.parens);
  * `unresolved_iff`, `member_accepted`, `this_unresolved` (bind.early.unresolved);
  * `assignment`, `assignment_iff`, `constant_iff`, `member_no_assignment` (bind.early.assignment);
  * `group_function_iff` (bind.early.group-function), `group_snippet_iff`
    (bind.early.group-snippet);
  * `await_iff`, `await_accessor`, `await_in_function`, `await_without_option`
    (bind.early.await), on `checkAsync`;
  * `checked_iff`: the theorems on `check` hold for `checkAsync`, the function that the
    subcommand `pkg-08-async-01` runs, too.

  `check` reports a code at the span of the directive, so a statement about one directive has the
  hypothesis `DistinctItems`: two items of start tags at the same span are the same item. Every
  source text satisfies it.
-/
import SvelteStatic.Pkg11Bindings02
import SvelteStatic.Pkg08Async01

namespace SvelteStatic.Pkg11Bindings02

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems itemSpan mem_fragVisits_iff)
open SvelteStatic.Pkg14ElementDirectives01 (ElementScope elementScope_iff kind_beq NotAtTopLevelTag
  HasText SingleExpression isNone_iff_notSingle)

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-! ## `check` and `Reported` -/

/-- The codes that only the rules of sec-bind-directive-early-errors report, and that do not depend
    on the mode. -/
def onlyBinds : Code → Bool
  | .bind_invalid_expression | .bind_invalid_parens | .bind_invalid_value
  | .bind_group_invalid_expression | .bind_group_invalid_snippet_parameter
  | .constant_binding => true
  | _ => false

theorem watched_of_onlyBinds {k : Code} (h : onlyBinds k = true) : watched k = true := by
  cases k <;> first | rfl | (cases h; done)

theorem reported_mode {r r' : Bool} {env : Env} {d : Directive} {dg : Diagnostic}
    (hw : onlyBinds dg.code = true) (h : Reported syn st o c r env d dg) :
    Reported syn st o c r' env d dg := by
  cases h with
  | expression h1 h2 h3 h4 => exact .expression h1 h2 h3 h4
  | arity h1 h2 => exact .arity h1 h2
  | parens h1 h2 => exact .parens h1 h2
  | groupFunction h1 h2 => exact .groupFunction h1 h2
  | groupSnippet h1 h2 h3 h4 => exact .groupSnippet h1 h2 h3 h4
  | unresolved h1 h2 h3 h4 => exact .unresolved h1 h2 h3 h4
  | assignment h1 h2 h3 =>
    cases h3 with
    | constant h => exact .assignment h1 h2 (.constant h)
    | _ => cases hw

/-- A `bind:` directive of the template, with the scope of its element, is one that
    `Ctx.binds` lists (sec-bind-directive). -/
theorem mem_binds_scope (P : Env → Directive → Prop) :
    (∃ b ∈ (mkCtx syn st o c).binds, P b.env b.d) ↔ ∃ e env d, BindAt st c e env d ∧ P env d := by
  unfold Ctx.binds
  simp only [List.mem_flatMap, mkCtx]
  constructor
  · rintro ⟨b, ⟨v, hv, n, hn, hb⟩, hP⟩
    cases n with
    | element e =>
      obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hb
      cases i with
      | directive d =>
        dsimp only at h
        split at h
        · rename_i hk
          cases h
          exact ⟨e, v.env, d, ⟨(elementScope_iff st c e v.env).mp ⟨v, hv, hn, rfl⟩, hi,
            (kind_beq _ _).mp hk⟩, hP⟩
        · cases h
      | _ => cases h
    | _ => cases hb
  · rintro ⟨e, env, d, ⟨hs, hi, hk⟩, hP⟩
    obtain ⟨v, hv, hn, rfl⟩ := (elementScope_iff st c e env).mpr hs
    refine ⟨⟨d, v.env, v.ancestors, e⟩, ⟨v, hv, _, hn, List.mem_filterMap.mpr ⟨_, hi, ?_⟩⟩, hP⟩
    simp only [hk]; rfl

theorem check_iff_base (dg : Diagnostic) (hw : watched dg.code = true) :
    dg ∈ check syn st o c ↔
      ((∃ e env d, BindAt st c e env d ∧
          Reported syn st o c (mkCtx syn st o c).runes env d dg) ∨
        dg ∈ (mkCtx syn st o c).checkAssignments) ∨
      ∃ r ∈ classRefOccs syn st c, dg ∈ ((mkCtx syn st o c).withRef r).base ∧ dg.span = r.ref.span := by
  rw [mem_check_iff syn st o c dg hw, mem_base_iff _ dg hw, mem_checkBinds_iff]
  rw [← mem_binds_scope syn st o c (fun env d =>
    Reported syn st o c (mkCtx syn st o c).runes env d dg)]
  exact Iff.rfl

/-- What `Ctx.checkAssignments` reports is no code of `onlyBinds`. -/
theorem assignments_code (x : Ctx) (dg : Diagnostic) (h : dg ∈ x.checkAssignments) :
    onlyBinds dg.code = false ∧ ∃ r ∈ x.refs, (r.ref.role = .assign ∨ r.ref.role = .update) ∧
      dg.span = r.ref.span := by
  unfold Ctx.checkAssignments at h
  obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
  split at h
  · rename_i hrole
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨?_, r, hr, ?_, rfl⟩
    · unfold Ctx.assignCode at hk
      split at hk
      · cases hk; rfl
      · split at hk
        · cases hk; rfl
        · split at hk
          · cases hk; rfl
          · split at hk
            · cases hk; rfl
            · cases hk
    · cases hr' : r.ref.role <;> rw [hr'] at hrole <;> revert hrole <;> decide
  · cases h

/-- **The early errors of binding expressions, both directions** (sec-bind-directive-early-errors):
    `check` reports `bind_invalid_expression`, `bind_invalid_parens`, `bind_invalid_value`,
    `bind_group_invalid_expression`, `bind_group_invalid_snippet_parameter` or `constant_binding`
    exactly for the `bind:` directives that meet the condition of the clause (`Reported`), at
    any depth of the template and in the scope of their element. -/
theorem only_binds_iff (dg : Diagnostic) (hw : onlyBinds dg.code = true) :
    dg ∈ check syn st o c ↔ ∃ e env d, BindAt st c e env d ∧
      Reported syn st o c (mkCtx syn st o c).runes env d dg := by
  have hw' := watched_of_onlyBinds hw
  rw [check_iff_base syn st o c dg hw']
  constructor
  · rintro ((h | h) | ⟨r, _, h, _⟩)
    · exact h
    · have := (assignments_code _ dg h).1; rw [hw] at this; cases this
    · rw [mem_base_iff _ dg hw', mem_checkBinds_iff] at h
      rcases h with ⟨b, hb, h⟩ | h
      · exact (mem_binds_scope syn st o c (fun env d =>
          Reported syn st o c (mkCtx syn st o c).runes env d dg)).mp
            ⟨b, hb, reported_mode syn st o c hw h⟩
      · have := (assignments_code _ dg h).1; rw [hw] at this; cases this
  · exact fun h => .inl (.inl h)

theorem reported_mem {dg : Diagnostic} {e : Element} {env : Env} {d : Directive}
    (hb : BindAt st c e env d) (h : Reported syn st o c (mkCtx syn st o c).runes env d dg)
    (hw : watched dg.code = true) : dg ∈ check syn st o c :=
  (check_iff_base syn st o c dg hw).mpr (.inl (.inl ⟨e, env, d, hb, h⟩))

/-! ## One directive -/

theorem elementScope_inTemplate {e : Element} {env : Env} (h : ElementScope st c e env) :
    InTemplate c e := by
  obtain ⟨v, hv, hn, _⟩ := (elementScope_iff st c e env).mpr h
  exact (mem_fragVisits_iff st c e).mp ⟨v, hv, hn⟩

/-- Every element of the template has a scope (sec-scope-tree). -/
theorem elementScope_exists {e : Element} (h : InTemplate c e) : ∃ env, ElementScope st c e env := by
  obtain ⟨v, hv, hn⟩ := (mem_fragVisits_iff st c e).mpr h
  exact ⟨v.env, (elementScope_iff st c e v.env).mp ⟨v, hv, hn, rfl⟩⟩

/-- `only_binds_iff` for a code at the span of one directive. -/
theorem at_directive_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) (k : Code)
    (hw : onlyBinds k = true) (hk' : k ≠ .constant_binding) :
    diag k d.span ∈ check syn st o c ↔ ∃ env, ElementScope st c e env ∧
      Reported syn st o c (mkCtx syn st o c).runes env d (diag k d.span) := by
  rw [only_binds_iff syn st o c _ hw]
  constructor
  · rintro ⟨e', env, d', ⟨hs, hi, _⟩, h⟩
    have hsp : d'.span = d.span := by
      generalize hdg : diag k d.span = dg at h
      cases h with
      | assignment _ _ h =>
        cases h with
        | constant => cases hdg; exact absurd rfl hk'
        | _ => cases hdg; cases hw
      | _ => exact (congrArg Diagnostic.span hdg).symm
    obtain ⟨rfl, h2⟩ := hdi e' e (elementScope_inTemplate st c hs) he _ hi _ hd hsp
    cases h2
    exact ⟨env, hs, h⟩
  · rintro ⟨env, hs, h⟩
    exact ⟨e, env, d, ⟨hs, hd, hk⟩, h⟩

/-! ## bind.early.missing-name, bind.early.text-value -/

/-- **bind.early.missing-name**: `check` reports `directive_missing_name` for a `bind:` directive
    exactly when the binding name is empty, with a value (`bind:={x}`) or without (`bind:`). -/
theorem missing_name_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (_ : d.kind = .bind)
    (ht : NotAtTopLevelTag c (.directive d)) :
    diag .directive_missing_name d.span ∈ check syn st o c ↔ d.name = "" :=
  Pkg14ElementDirectives01.missing_name_iff syn st o c hdi he hd ht

/-- **bind.early.text-value**: `check` reports `directive_invalid_value` for a `bind:` directive
    exactly when its value contains text, has more than one expression tag, or is an empty quoted
    value (a value without a chunk). So a shorthand (`d.value = none`) and a value that is one
    expression tag, quoted or not, are the only accepted forms. (`.boolean` is the value of an
    attribute without `=`; a directive without `=` has no value.) -/
theorem text_value_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (ht : NotAtTopLevelTag c (.directive d)) :
    diag .directive_invalid_value d.span ∈ check syn st o c ↔
      ∃ v, d.value = some v ∧ v ≠ .boolean ∧
        (HasText v ∨ v.chunkList.length > 1 ∨ v.chunkList = []) := by
  have key : Ctx.invalidDirectiveValue d = true ↔ ∃ v, d.value = some v ∧ v ≠ .boolean ∧
      (HasText v ∨ v.chunkList.length > 1 ∨ v.chunkList = []) := by
    unfold Ctx.invalidDirectiveValue
    cases hv : d.value with
    | none => simp
    | some v =>
      simp only [hk, Option.some.injEq, exists_eq_left']
      cases v with
      | boolean => simp [Ctx.valueHasText]
      | expression ex s p => simp [Ctx.valueHasText, HasText, AttrValue.chunkList]
      | chunks q cs =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, Bool.or_eq_true]
        refine or_congr ?_ ?_
        · unfold Ctx.valueHasText HasText AttrValue.chunkList
          rw [List.any_eq_true]
          constructor
          · rintro ⟨x, hx, h⟩
            cases x with
            | text r d s => exact ⟨r, d, s, hx⟩
            | _ => cases h
          · rintro ⟨r, d, s, h⟩; exact ⟨_, h, rfl⟩
        · simp only [AttrValue.chunkList, bne_iff_ne]
          rw [← List.length_eq_zero_iff]
          omega
  rw [← key]
  refine ⟨fun h => ?_, fun h =>
    (Pkg14ElementDirectives01.mem_check_iff syn st o c _ rfl).mpr (.item he (.value hd h))⟩
  have h := (Pkg14ElementDirectives01.mem_check_iff syn st o c _ rfl).mp h
  generalize hdg : diag Code.directive_invalid_value d.span = dg at h
  cases h with
  | item he' h =>
    cases h with
    | value hd' hn =>
      obtain ⟨-, h⟩ := hdi _ e he' he _ hd' _ hd (congrArg Diagnostic.span hdg).symm
      cases h; exact hn
    | _ => cases hdg
  | optionValue he' hd' _ => exact (ht.1 _ he' _ hd' (congrArg Diagnostic.span hdg).symm).elim
  | _ => cases hdg

/-! ## bind.early.duplicate -/

/-- The item `i` is an attribute named `n` or a `bind:` directive with the binding name `n`
    (bind.early.duplicate). -/
def Named (i : AttrItem) (n : String) : Prop :=
  (∃ a, i = .attribute a ∧ a.name = n) ∨ ∃ d, i = .directive d ∧ d.kind = .bind ∧ d.name = n

theorem plain_named (i : AttrItem) (n : String) :
    Pkg14ElementDirectives01.Plain i n ↔ n ≠ "this" ∧ Named i n := Iff.rfl

theorem sameKey_named {i i' : AttrItem} {n : String} (h : Named i n) :
    Pkg14ElementDirectives01.SameKey i' i ↔ n ≠ "this" ∧ Named i' n := by
  constructor
  · intro hs
    cases hs with
    | @plain _ _ n' h1 h2 =>
      have : n' = n := by
        rcases h with ⟨a, rfl, rfl⟩ | ⟨d, rfl, _, rfl⟩ <;>
          rcases h2.2 with ⟨_, h, h'⟩ | ⟨_, h, _, h'⟩ <;> cases h <;> exact h'.symm
      subst this; exact h1
    | class_ _ hk _ | style _ hk _ =>
      rcases h with ⟨_, h, _⟩ | ⟨_, h, hb, _⟩ <;> cases h
      rw [hk] at hb; cases hb
  · rintro ⟨h1, h2⟩; exact .plain ⟨h1, h2⟩ ⟨h1, h⟩

/-- **bind.early.duplicate, both directions**: `check` reports `attribute_duplicate` for a `bind:`
    directive exactly when its binding name is not `this` and an earlier item of the same start tag
    is a `bind:` directive with the same binding name or an attribute with that name. The host is
    any element, so an element or a component. Names are compared as Strings, so
    case-sensitively, and no `class:` or `style:` directive counts. -/
theorem duplicate_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (ht : NotAtTopLevelTag c (.directive d)) :
    diag .attribute_duplicate d.span ∈ check syn st o c ↔
      d.name ≠ "this" ∧ ∃ l r, e.attributes = l ++ .directive d :: r ∧ ∃ i ∈ l, Named i d.name := by
  rw [show d.span = itemSpan (.directive d) from rfl,
    Pkg14ElementDirectives01.duplicate_iff syn st o c hdi he hd ht]
  have hn : Named (.directive d) d.name := .inr ⟨d, rfl, hk, rfl⟩
  constructor
  · rintro ⟨l, r, hs, i, hi, h⟩
    obtain ⟨h1, h2⟩ := (sameKey_named hn).mp h
    exact ⟨h1, l, r, hs, i, hi, h2⟩
  · rintro ⟨h1, l, r, hs, i, hi, h2⟩
    exact ⟨l, r, hs, i, hi, (sameKey_named hn).mpr ⟨h1, h2⟩⟩

/-- **bind.early.duplicate**, the other order: `check` reports `attribute_duplicate` for an attribute
    exactly when its name is not `this` and an earlier item is an attribute or a `bind:` directive
    with that name. -/
theorem duplicate_attribute_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {a : Attribute} (ha : .attribute a ∈ e.attributes) (ht : NotAtTopLevelTag c (.attribute a)) :
    diag .attribute_duplicate a.span ∈ check syn st o c ↔
      a.name ≠ "this" ∧ ∃ l r, e.attributes = l ++ .attribute a :: r ∧ ∃ i ∈ l, Named i a.name := by
  rw [show a.span = itemSpan (.attribute a) from rfl,
    Pkg14ElementDirectives01.duplicate_iff syn st o c hdi he ha ht]
  have hn : Named (.attribute a) a.name := .inl ⟨a, rfl, rfl⟩
  constructor
  · rintro ⟨l, r, hs, i, hi, h⟩
    obtain ⟨h1, h2⟩ := (sameKey_named hn).mp h
    exact ⟨h1, l, r, hs, i, hi, h2⟩
  · rintro ⟨h1, l, r, hs, i, hi, h2⟩
    exact ⟨l, r, hs, i, hi, (sameKey_named hn).mpr ⟨h1, h2⟩⟩

/-- **bind.early.duplicate, the error half**: a start tag with two items of the same name other
    than `this`, each a `bind:` directive or an attribute, in either order and with any items
    before, between and after them, is rejected with `attribute_duplicate` at the later one. No
    hypothesis on spans is needed. -/
theorem duplicate_pair {e : Element} (he : InTemplate c e) {l m r : List AttrItem} {i j : AttrItem}
    {n : String} (hs : e.attributes = l ++ i :: m ++ j :: r) (hn : n ≠ "this") (hi : Named i n)
    (hj : Named j n) : diag .attribute_duplicate (itemSpan j) ∈ check syn st o c :=
  (Pkg14ElementDirectives01.mem_check_iff syn st o c _ rfl).mpr
    (.duplicate (i := j) (.inl he) ⟨l ++ i :: m, r, hs, i, by simp, .plain ⟨hn, hi⟩ ⟨hn, hj⟩⟩)

/-- **bind.early.duplicate**: `bind:this` may occur any number of times. -/
theorem this_repeated (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) (hn : d.name = "this")
    (ht : NotAtTopLevelTag c (.directive d)) :
    diag .attribute_duplicate d.span ∉ check syn st o c := by
  rw [duplicate_iff syn st o c hdi he hd hk ht]
  exact fun h => h.1 hn

/-- **bind.early.duplicate, the comparison**: a `bind:` directive is not reported when no earlier
    `bind:` directive or attribute has exactly its name; names that differ only in case
    (`bind:value` and `VALUE`) differ. `class:` and `style:` directives (and every other kind of
    item) with the same name before it do not matter. -/
theorem class_style_never (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (ht : NotAtTopLevelTag c (.directive d))
    (h : ∀ l r, e.attributes = l ++ .directive d :: r → ∀ i ∈ l,
      (∃ a, i = .attribute a ∧ a.name ≠ d.name) ∨
      (∃ d', i = .directive d' ∧ (d'.kind = .bind → d'.name ≠ d.name)) ∨
      (∃ j sp, i = .spread j sp) ∨ ∃ j sp, i = .attach j sp) :
    diag .attribute_duplicate d.span ∉ check syn st o c := by
  rw [duplicate_iff syn st o c hdi he hd hk ht]
  rintro ⟨_, l, r, hs, i, hi, hn⟩
  rcases h l r hs i hi with ⟨a, rfl, h⟩ | ⟨d', rfl, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases hn with ⟨_, h', h2⟩ | ⟨_, h', h1, h2⟩ <;> cases h'
  · exact h h2
  · exact h h1 h2

/-- **bind.early.duplicate, the last sentence**: a `class:` or `style:` directive is not reported
    for a `bind:` directive or an attribute before it: only a directive of its own kind counts, and
    none counts for the name `this` (attr.duplicate). -/
theorem class_style_after (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .class_ ∨ d.kind = .style)
    (ht : NotAtTopLevelTag c (.directive d)) :
    diag .attribute_duplicate d.span ∈ check syn st o c ↔
      ∃ l r, e.attributes = l ++ .directive d :: r ∧
        ∃ d', .directive d' ∈ l ∧ d'.kind = d.kind ∧ d'.name = d.name ∧ d.name ≠ "this" := by
  rw [show d.span = itemSpan (.directive d) from rfl,
    Pkg14ElementDirectives01.duplicate_iff syn st o c hdi he hd ht]
  constructor
  · rintro ⟨l, r, hs, i, hi, h⟩
    cases h with
    | plain _ h =>
      obtain ⟨_, ⟨_, h, _⟩ | ⟨_, h, hb, _⟩⟩ := h
      · cases h
      · cases h; rcases hk with hk | hk <;> rw [hk] at hb <;> cases hb
    | class_ h1 h2 hn ht | style h1 h2 hn ht => exact ⟨l, r, hs, _, hi, h1.trans h2.symm, hn, hn ▸ ht⟩
  · rintro ⟨l, r, hs, d', hd', h1, hn, ht⟩
    rcases hk with hk | hk
    · exact ⟨l, r, hs, _, hd', .class_ (h1.trans hk) hk hn (hn ▸ ht)⟩
    · exact ⟨l, r, hs, _, hd', .style (h1.trans hk) hk hn (hn ▸ ht)⟩

/-! ## bind.early.expression, bind.early.function-arity, bind.early.parens -/

/-- The accepted forms of a binding expression (bind.early.expression, bind.early.function-arity):
    an identifier reference, a member expression whose innermost object is one, or a sequence
    expression with two operands. -/
def Allowed (d : Directive) : Prop :=
  (∃ n sp, Reference syn d n sp) ∨ (∃ n, Member syn d n) ∨ ∃ ops, Sequence syn d ops ∧ ops.length = 2

variable (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
  (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
include hdi he hd hk

/-- **bind.early.expression and bind.early.function-arity**: `check` reports
    `bind_invalid_expression` for a `bind:` directive that has a binding expression exactly when
    the binding expression has none of the accepted forms. -/
theorem invalid_expression_iff :
    diag .bind_invalid_expression d.span ∈ check syn st o c ↔ HasExpression d ∧ ¬ Allowed syn d := by
  rw [at_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, _, h⟩
    generalize hdg : diag Code.bind_invalid_expression d.span = dg at h
    cases h with
    | expression h1 h2 h3 h4 =>
      refine ⟨h1, ?_⟩
      rintro (⟨n, sp, h⟩ | ⟨n, h⟩ | ⟨ops, h, _⟩)
      · exact h3 _ _ h
      · exact h4 _ h
      · exact h2 _ h
    | @arity ops h hl =>
      obtain ⟨ex, f, hv, hb, hs⟩ := h
      have hb' := (bare_iff _ _).mp hb
      refine ⟨.inr ⟨ex, hv⟩, ?_⟩
      rintro (⟨n, sp, h⟩ | ⟨n, h⟩ | ⟨ops', h, hl'⟩)
      · have := ((reference_value hv n sp).mp h).1
        rw [hb'.1, hs] at this; cases this
      · obtain ⟨⟨_, _, _, h⟩, _⟩ := (member_value hv n).mp h
        rw [hb'.1, hs] at h; cases h
      · have := (sequence_value hv ops').mp h
        rw [hb'.1, hs] at this; cases this; exact hl hl'
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨h1, h2⟩
    obtain ⟨env, hs⟩ := elementScope_exists st c he
    refine ⟨env, hs, ?_⟩
    by_cases hq : ∃ ops, Sequence syn d ops
    · obtain ⟨ops, hq⟩ := hq
      exact .arity hq (fun hl => h2 (.inr (.inr ⟨ops, hq, hl⟩)))
    · exact .expression h1 (fun ops h => hq ⟨ops, h⟩) (fun n sp h => h2 (.inl ⟨n, sp, h⟩))
        (fun n h => h2 (.inr (.inl ⟨n, h⟩)))

/-- **bind.early.expression**: for a binding expression that is not a sequence expression, `check`
    reports `bind_invalid_expression` exactly when it is neither an identifier reference nor a
    member expression whose innermost object is an identifier reference. -/
theorem expression_iff (hx : HasExpression d) (hq : ∀ ops, ¬ Sequence syn d ops) :
    diag .bind_invalid_expression d.span ∈ check syn st o c ↔
      ¬ ((∃ n sp, Reference syn d n sp) ∨ ∃ n, Member syn d n) := by
  rw [invalid_expression_iff syn st o c hdi he hd hk]
  unfold Allowed
  constructor
  · rintro ⟨_, h⟩ (h' | h')
    · exact h (.inl h')
    · exact h (.inr (.inl h'))
  · refine fun h => ⟨hx, ?_⟩
    rintro (h' | h' | ⟨ops, h', _⟩)
    · exact h (.inl h')
    · exact h (.inr h')
    · exact hq _ h'

/-- **bind.early.expression**: a `bind:this` directive without a value is rejected. -/
theorem this_shorthand (hv : d.value = none) (hn : d.name = "this") :
    diag .bind_invalid_expression d.span ∈ check syn st o c := by
  rw [invalid_expression_iff syn st o c hdi he hd hk]
  refine ⟨.inl hv, ?_⟩
  have h := shorthand_none hv
  rintro (⟨n, sp, ⟨_, h', _⟩ | ⟨e, _, h', _⟩⟩ | ⟨n, e, _, _, _, _, h', _⟩ | ⟨ops, ⟨e, _, h', _⟩, _⟩)
  · exact h' hn
  · exact h e h'
  · exact h e h'
  · exact h e h'

/-- **bind.early.expression, the rejected forms**: a value that is, without the parentheses and the
    TypeScript-only wrappers around it, neither an identifier, nor a member expression, nor a
    sequence expression, is rejected: `this`, an optional chain, a call, a `new` expression, a
    literal, an assignment, an array or object literal, an `await` expression (the NOTE on
    `bind:value={await x}`) or an operator expression. -/
theorem invalid_other {ex f : Js} (hv : ValueExpression d ex) (hb : Bare syn ex f)
    (h1 : ∀ n, syn.shape f ≠ .identifier n) (h2 : ∀ o k b, syn.shape f ≠ .member o k b)
    (h3 : ∀ ops, syn.shape f ≠ .sequence ops) :
    diag .bind_invalid_expression d.span ∈ check syn st o c := by
  rw [invalid_expression_iff syn st o c hdi he hd hk]
  have hb' := ((bare_iff _ _).mp hb).1
  refine ⟨.inr ⟨ex, hv⟩, ?_⟩
  rintro (⟨n, sp, h⟩ | ⟨n, h⟩ | ⟨ops, h, _⟩)
  · exact h1 n (hb' ▸ ((reference_value hv n sp).mp h).1)
  · obtain ⟨⟨o, k, b, h⟩, _⟩ := (member_value hv n).mp h
    exact h2 o k b (hb' ▸ h)
  · exact h3 ops (hb' ▸ (sequence_value hv ops).mp h)

/-- **bind.early.expression, member expressions**: a member expression is accepted exactly when
    following the objects leads to an identifier; so `this.a`, `f().a`, `new X().a`, `'a'.b` and
    `a?.b.c`, whose innermost object is something else, are rejected. -/
theorem invalid_member {ex f ob : Js} {k : JsKey} {b : Bool} (hv : ValueExpression d ex)
    (hb : Bare syn ex f) (hs : syn.shape f = .member ob k b) :
    diag .bind_invalid_expression d.span ∈ check syn st o c ↔ ¬ ∃ n, InnermostObject syn f n := by
  have hb' := ((bare_iff _ _).mp hb).1
  rw [expression_iff syn st o c hdi he hd hk (.inr ⟨ex, hv⟩) (fun ops h => by
    have := (sequence_value hv ops).mp h; rw [hb', hs] at this; cases this)]
  refine not_congr ⟨?_, ?_⟩
  · rintro (⟨n, sp, h⟩ | ⟨n, ex', f', _, _, _, hv', hbb, _, hi⟩)
    · have := ((reference_value hv n sp).mp h).1; rw [hb', hs] at this; cases this
    · cases valueExpression_unique hv hv'
      have := ((bare_iff _ _).mp hbb).1
      exact ⟨n, hb'.symm.trans this ▸ hi⟩
  · rintro ⟨n, h⟩; exact .inr ⟨n, ex, f, _, _, _, hv, hb, hs, h⟩

/-- **bind.early.function-arity**: for a binding expression that is a sequence expression, in
    parentheses or not, `check` reports `bind_invalid_expression` exactly when the number of its
    operands is not two. -/
theorem arity_iff {ops : List Js} (hq : Sequence syn d ops) :
    diag .bind_invalid_expression d.span ∈ check syn st o c ↔ ops.length ≠ 2 := by
  constructor
  · intro h hl
    exact ((invalid_expression_iff syn st o c hdi he hd hk).mp h).2 (.inr (.inr ⟨ops, hq, hl⟩))
  · intro hl
    obtain ⟨env, hs⟩ := elementScope_exists st c he
    exact (at_directive_iff syn st o c hdi he hd hk _ rfl (by decide)).mpr ⟨env, hs, .arity hq hl⟩

/-- **bind.early.parens**: `check` reports `bind_invalid_parens` for a `bind:` directive exactly when
    the binding expression is a sequence expression enclosed in parentheses. Parentheses around
    an operand of the sequence (`(get), set`) or around an identifier do not count. -/
theorem parens_iff :
    diag .bind_invalid_parens d.span ∈ check syn st o c ↔
      (∃ ops, Sequence syn d ops) ∧ Parenthesized syn d := by
  rw [at_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, _, h⟩
    generalize hdg : diag Code.bind_invalid_parens d.span = dg at h
    cases h with
    | parens h1 h2 => exact ⟨⟨_, h1⟩, h2⟩
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨⟨ops, h1⟩, h2⟩
    obtain ⟨env, hs⟩ := elementScope_exists st c he
    exact ⟨env, hs, .parens h1 h2⟩

/-! ## bind.early.group-function, bind.early.group-snippet -/

/-- **bind.early.group-function**: `check` reports `bind_group_invalid_expression` for a `bind:`
    directive exactly when the binding name is `group` and the binding expression is a sequence
    expression, with any number of operands and in parentheses or not. Nothing is assumed about
    the bound element, so this holds for components too. -/
theorem group_function_iff :
    diag .bind_group_invalid_expression d.span ∈ check syn st o c ↔
      d.name = "group" ∧ ∃ ops, Sequence syn d ops := by
  rw [at_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, _, h⟩
    generalize hdg : diag Code.bind_group_invalid_expression d.span = dg at h
    cases h with
    | groupFunction h1 h2 => exact ⟨h1, _, h2⟩
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨h1, ops, h2⟩
    obtain ⟨env, hs⟩ := elementScope_exists st c he
    exact ⟨env, hs, .groupFunction h1 h2⟩

/-- **bind.early.group-snippet**: `check` reports `bind_group_invalid_snippet_parameter` for a
    `bind:` directive exactly when the binding name is `group`, the binding expression is a member
    expression, and its innermost object resolves, in the scope of the element
    (sec-resolvebinding), to a parameter of a snippet block. -/
theorem group_snippet_iff :
    diag .bind_group_invalid_snippet_parameter d.span ∈ check syn st o c ↔
      d.name = "group" ∧ ∃ env n b, ElementScope st c e env ∧ Member syn d n ∧
        resolve env n = some b ∧ b.form = .snippetParam := by
  rw [at_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, hs, h⟩
    generalize hdg : diag Code.bind_group_invalid_snippet_parameter d.span = dg at h
    cases h with
    | groupSnippet h1 h2 h3 h4 => exact ⟨h1, env, _, _, hs, h2, h3, h4⟩
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨h1, env, n, b, hs, h2, h3, h4⟩
    exact ⟨env, hs, .groupSnippet h1 h2 h3 h4⟩

/-! ## bind.early.unresolved -/

/-- **bind.early.unresolved**: `check` reports `bind_invalid_value` for a `bind:` directive exactly
    when the binding name is not `this` and the binding expression is an identifier reference that
    does not resolve to a binding in the scope of the element (sec-resolvebinding) and is no
    store subscription (which is a binding, sec-store-subscription-classification). -/
theorem unresolved_iff :
    diag .bind_invalid_value d.span ∈ check syn st o c ↔
      d.name ≠ "this" ∧ ∃ env n sp, ElementScope st c e env ∧ Reference syn d n sp ∧
        resolve env n = none ∧ ¬ StoreSubscription syn st o c n := by
  rw [at_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, hs, h⟩
    generalize hdg : diag Code.bind_invalid_value d.span = dg at h
    cases h with
    | unresolved h1 h2 h3 h4 => exact ⟨h1, env, _, _, hs, h2, h3, h4⟩
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨h1, env, n, sp, hs, h2, h3, h4⟩
    exact ⟨env, hs, .unresolved h1 h2 h3 h4⟩

/-- **bind.early.unresolved, member expressions**: a member expression whose innermost object is an
    identifier is rejected neither with `bind_invalid_value` nor with `bind_invalid_expression`,
    whether or not the identifier resolves and whatever the binding name is, `group` included. -/
theorem member_accepted {n : String} (hm : Member syn d n) :
    diag .bind_invalid_value d.span ∉ check syn st o c ∧
      diag .bind_invalid_expression d.span ∉ check syn st o c := by
  constructor
  · rw [unresolved_iff syn st o c hdi he hd hk]
    rintro ⟨_, env, n', sp, _, h, _⟩
    obtain ⟨ex, f, o, k, b, hv, hb, hs, _⟩ := hm
    have := ((reference_value hv n' sp).mp h).1
    rw [((bare_iff _ _).mp hb).1, hs] at this; cases this
  · rw [invalid_expression_iff syn st o c hdi he hd hk]
    exact fun h => h.2 (.inr (.inl ⟨n, hm⟩))

/-- **bind.early.unresolved, `bind:this`**: a `bind:this` directive may target an identifier that
    does not resolve: it gets neither `bind_invalid_value` nor `bind_invalid_expression`. -/
theorem this_unresolved (hn : d.name = "this") {n : String} {sp : Span}
    (hr : Reference syn d n sp) :
    diag .bind_invalid_value d.span ∉ check syn st o c ∧
      diag .bind_invalid_expression d.span ∉ check syn st o c := by
  constructor
  · rw [unresolved_iff syn st o c hdi he hd hk]; exact fun h => h.1 hn
  · rw [invalid_expression_iff syn st o c hdi he hd hk]
    exact fun h => h.2 (.inl ⟨n, sp, hr⟩)

end

/-! ## bind.early.assignment -/

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

theorem watched_of_assignError {r : Bool} {b : Binding} {code : Code}
    (h : AssignError syn c r b code) : watched code = true := by cases h <;> rfl

/-- **bind.early.assignment, the error half**: a `bind:` directive (`bind:this` and `bind:group`
    included) whose binding expression is an identifier reference that resolves to the binding `b`
    is rejected, at the identifier, with the code that sec-assignments-early-errors gives an
    assignment by a `bind:` directive to `b` (`AssignError`). -/
theorem assignment {e : Element} {env : Env} {d : Directive} (hb : BindAt st c e env d) {n : String}
    {sp : Span} (hr : Reference syn d n sp) {b : Binding} (hs : resolve env n = some b)
    {code : Code} (hc : AssignError syn c (mkCtx syn st o c).runes b code) :
    diag code sp ∈ check syn st o c :=
  reported_mem syn st o c hb (.assignment hr hs hc) (watched_of_assignError syn c hc)

/-- Nothing but `bind:` directives assigns at `sp`: no assignment or update expression has its
    target there, and no class expression its name. In a source text this holds for the span of the
    identifier of a binding expression, which is the whole expression. -/
def NoOtherAt (sp : Span) : Prop :=
  (∀ r ∈ refOccs syn st c, r.ref.role = .assign ∨ r.ref.role = .update → r.ref.span ≠ sp) ∧
    ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ sp

/-- **bind.early.assignment, both directions**: at the identifier of a binding expression, `check`
    reports a code of sec-assignments-early-errors exactly when a `bind:` directive whose binding
    expression is that identifier assigns a binding that gives the code. Other binding expressions,
    function bindings in particular, are no assignment of an identifier. -/
theorem assignment_iff {sp : Span} (h1 : NoOtherAt syn st c sp) {code : Code}
    (hw : code = .constant_binding ∨ code = .constant_assignment ∨
      code = .each_item_invalid_assignment ∨ code = .snippet_parameter_assignment) :
    diag code sp ∈ check syn st o c ↔ ∃ e env d n b, BindAt st c e env d ∧ Reference syn d n sp ∧
      resolve env n = some b ∧ AssignError syn c (mkCtx syn st o c).runes b code := by
  constructor
  · intro h
    rw [check_iff_base syn st o c _ (by rcases hw with rfl | rfl | rfl | rfl <;> rfl)] at h
    rcases h with (⟨e, env, d, hb, h⟩ | h) | ⟨r, hr, _, hs⟩
    · generalize hdg : diag code sp = dg at h
      cases h with
      | assignment hr hs hc =>
        cases hdg; exact ⟨e, env, d, _, _, hb, hr, hs, hc⟩
      | _ => cases hdg; rcases hw with h | h | h | h <;> cases h
    · obtain ⟨_, r, hr, hrole, hs⟩ := assignments_code _ _ h
      exact absurd hs.symm (h1.1 r hr hrole)
    · exact absurd hs.symm (h1.2 r hr)
  · rintro ⟨e, env, d, n, b, hb, hr, hs, hc⟩
    exact assignment syn st o c hb hr hs hc

/-- **bind.early.assignment, `constant_binding`** (scope.assign.binding-const), without a hypothesis:
    `check` reports this code exactly for the identifiers that are the binding expression of a
    `bind:` directive and resolve to a constant or import binding, in every mode. -/
theorem constant_iff (sp : Span) :
    diag .constant_binding sp ∈ check syn st o c ↔ ∃ e env d n b, BindAt st c e env d ∧
      Reference syn d n sp ∧ resolve env n = some b ∧ ConstantBinding b := by
  rw [only_binds_iff syn st o c _ rfl]
  constructor
  · rintro ⟨e, env, d, hb, h⟩
    generalize hdg : diag Code.constant_binding sp = dg at h
    cases h with
    | assignment hr hs hc =>
      cases hc with
      | constant h => cases hdg; exact ⟨e, env, d, _, _, hb, hr, hs, h⟩
      | _ => cases hdg
    | _ => cases hdg
  · rintro ⟨e, env, d, n, b, hb, hr, hs, h⟩
    exact ⟨e, env, d, hb, .assignment hr hs (.constant h)⟩

/-- **bind.early.assignment, member expressions and function bindings** (scope.assign.allowed): a
    `bind:` directive whose binding expression is a member expression or a sequence expression
    gives no code of sec-assignments, whatever its innermost object resolves to (a constant, an
    import, an each item or a snippet parameter). -/
theorem member_no_assignment {env : Env} {d : Directive} {r : Bool} {code : Code} {sp : Span}
    (hm : (∃ n, Member syn d n) ∨ ∃ ops, Sequence syn d ops)
    (hw : code = .constant_binding ∨ code = .constant_assignment ∨
      code = .each_item_invalid_assignment ∨ code = .snippet_parameter_assignment) :
    ¬ Reported syn st o c r env d (diag code sp) := by
  intro h
  generalize hdg : diag code sp = dg at h
  cases h with
  | assignment hr _ _ =>
    rcases hm with ⟨n, ex, f, _, _, _, hv, hb, hs, _⟩ | ⟨ops, ex, f, hv, hb, hs⟩ <;>
    · have := ((reference_value hv _ _).mp hr).1
      rw [((bare_iff _ _).mp hb).1, hs] at this; cases this
  | _ => cases hdg; rcases hw with h | h | h | h <;> cases h

end

/-! ## bind.early.await -/

section
open SvelteStatic.Pkg08Async01 SvelteStatic.Unified
open SvelteStatic.Es (Es)

variable (u : UInput) (c : Component)

/-- The `await` with the ancestors `p` in the tree of a binding expression counts for
    bind.early.await: every function around it is an arrow function that is the getter or the setter
    of the function binding, and it is in no argument of a `$derived(...)` call. -/
def Counts (p : List Step) : Prop :=
  InTemplateExpr true p ∧ ∀ q ∈ p, ¬RuneArg (runesOf (u.ctx c)) "$derived" q

/-- The binding expression is the only expression at its span that never accepts an `await`, as in
    every component that comes from a source text. -/
def SoleAt (ex : Js) : Prop :=
  ∀ v ∈ fragVisits (u.ctx c).st c, ∀ n ∈ v.nodes, ∀ js k, Position n js k → k ≠ .allowed →
    js.span = ex.span → js = ex ∧ k = .binding

theorem binding_position {e : Element} {d : Directive} (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .bind) {ex : Js} (hv : ValueExpression d ex) :
    Position (.element e) ex .binding := by
  obtain ⟨v, sp, hv, hc⟩ := hv
  refine .bind hd hk hv ?_
  unfold valueExprs
  rw [hc]; simp

/-- **bind.early.await, both directions**: `checkAsync` reports `illegal_await_expression` for a
    binding expression exactly when the option `experimental.async` is `true` and the expression
    contains an await expression that counts (`Counts`). The one excepted await expression is the
    whole binding expression (`p = []`), which gets `bind_invalid_expression` (bind.early.expression,
    `invalid_other`). -/
theorem await_iff {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) {ex : Js} (hv : ValueExpression d ex)
    (h1 : SoleAt u c ex) :
    (∃ dg ∈ checkAsync u c, dg.code.name = "illegal_await_expression" ∧ dg.span = ex.span) ↔
      asyncOn u c ∧ ∃ t ∈ (treesOf u.groups).tmpl ex, ∃ p a sp, At t p (.await a sp) ∧
        Counts u c p ∧ p ≠ [] := by
  rw [illegal_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨v, hv', n, hn, js, k, hp, hk', hsp, t, ht, p, a, sp, ha, hi, hr, hb⟩
    obtain ⟨rfl, rfl⟩ := h1 v hv' n hn js k hp hk' hsp
    exact ⟨t, ht, p, a, sp, ha, ⟨hi, hr⟩, fun h => hb ⟨rfl, h⟩⟩
  · rintro ⟨t, ht, p, a, sp, ha, ⟨hi, hr⟩, hb⟩
    obtain ⟨v, hv', hn⟩ := (mem_fragVisits_iff (u.ctx c).st c e).mpr he
    exact ⟨v, hv', _, hn, ex, .binding, binding_position hd hk hv, by simp, rfl, t, ht, p, a, sp, ha,
      hi, hr, fun h => hb h.2⟩

/-- **bind.early.await, function bindings**: an `await` in the body (or in a parameter) of an arrow
    function `f` that is the getter or the setter of the function binding, with no function in
    between and in no argument of `$derived(...)`, counts. -/
theorem await_accessor {pre : List Step} {f : Step} {ks : List Es} {sp : Span} {s : Slot}
    (ha : isArrow f.node = true) (hpre : ∀ q ∈ pre, ¬IsFunction q.node)
    (hr : ∀ q ∈ pre ++ [f, ⟨.node "SequenceExpression" ks sp, s⟩],
      ¬RuneArg (runesOf (u.ctx c)) "$derived" q) :
    Counts u c (pre ++ [f, ⟨.node "SequenceExpression" ks sp, s⟩]) := by
  refine ⟨?_, hr⟩
  cases accessor_suspending (runesOf (u.ctx c)) (ks := ks) (sp := sp) (s := s) ha hpre with
  | template h => exact h
  | derived h =>
    obtain ⟨p1, q, p2, h, hq, _⟩ := h
    exact absurd hq (hr q (h ▸ by simp))

/-- **bind.early.await, other functions**: an `await` in a function `f` that is not such an arrow
    function (a function expression, a function nested in the getter or the setter, a function in
    a computed key: any function whose only ancestor is not the sequence expression) does not
    count. -/
theorem await_in_function {pre post : List Step} {f : Step} (hf : IsFunction f.node)
    (h : isArrow f.node = false ∨ ¬∃ ks sp s, post = [⟨.node "SequenceExpression" ks sp, s⟩]) : ¬ Counts u c (pre ++ f :: post) := by
  rintro ⟨hi, _⟩
  obtain ⟨_, ⟨_, _, _, _, _, ha⟩, hp⟩ := hi pre f post rfl hf
  rcases h with h | h
  · rw [ha] at h; cases h
  · exact h hp

/-- **bind.early.await, without the option**: when `experimental.async` is not `true`, an await
    expression that counts is rejected with `experimental_async`, at the await expression, and no
    `illegal_await_expression` is reported. -/
theorem await_without_option (ho : ¬asyncOn u c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) {ex : Js} (hv : ValueExpression d ex)
    {t : Es} (ht : t ∈ (treesOf u.groups).tmpl ex) {p : List Step} {a : Es} {sp : Span}
    (ha : At t p (.await a sp)) (hc : Counts u c p) :
    (∃ dg ∈ checkAsync u c, dg.code.name = "experimental_async" ∧ dg.span = sp) ∧
      ∀ dg ∈ checkAsync u c, dg.code.name ≠ "illegal_await_expression" := by
  obtain ⟨v, hv', hn⟩ := (mem_fragVisits_iff (u.ctx c).st c e).mpr he
  refine ⟨required_template u c ho hv' hn (binding_position hd hk hv) ht ha hc.1, ?_⟩
  intro dg hdg hname
  exact ho ((illegal_iff u c dg.span).mp ⟨dg, hdg, hname, rfl⟩).1

/-! ## The function that the executable runs -/

/-- **The codes of this package in the output of the executable**: `checkAsync` (the subcommand
    `pkg-08-async-01`) reports an error of `check`, other than the codes for `await`, exactly when
    `check` does, with the oracle answers and the options of the input (sec-diagnostic-codes). So
    every theorem on `check` above holds for it. -/
theorem checked_iff (k : Code) (sp : Span) (hs : k.severity = .error)
    (ht : k ≠ .textarea_invalid_content) (ha : isAwaitDiag ⟨.base k, sp⟩ = false) :
    (⟨.base k, sp⟩ : UDiag) ∈ checkAsync u c ↔
      diag k sp ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c := by
  rw [checkAsync_other u c _ ha, mem_unified_iff u c k sp hs ht]

/-- `checked_iff` applies to every code of this package that is not a code for `await`. -/
theorem package_codes (k : Code) (sp : Span) (h : watched k = true ∨ k = .directive_missing_name ∨
    k = .directive_invalid_value ∨ k = .attribute_duplicate) :
    k.severity = .error ∧ k ≠ .textarea_invalid_content ∧ isAwaitDiag ⟨.base k, sp⟩ = false := by
  rcases h with h | rfl | rfl | rfl
  · cases k <;> first | (cases h; done) | exact ⟨rfl, by decide, rfl⟩
  all_goals exact ⟨rfl, by decide, rfl⟩

end

end SvelteStatic.Pkg11Bindings02
