/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: the early errors of the `use:`,
  `class:` and `style:` directives and of attach tags (sec-use-directive-early-errors,
  sec-class-directive-early-errors, sec-style-directive-early-errors,
  sec-attach-tag-early-errors), stated for `check`, the function that the subcommands `check` and
  `element-directives` of `svelte-model` run.

  * use.name.missing, class.name.missing, style.name.missing: `missing_name`, `missing_name_iff`
  * use.value.invalid, class.value.invalid: `invalid_value`, `invalid_value_iff`, `notSingle_iff`
  * use.component, class.component, style.component: `on_component`, `on_component_iff`
  * use.await, attach.await: `directive_await`, `attach_await`, `directive_await_disabled`,
    `attach_await_disabled`, `illegal_await_iff`
  * style.modifier.invalid: `style_modifier`, `style_modifier_iff`, `badStyleModifiers_iff`
  * style.duplicate: `style_duplicate`, `style_duplicate_iff`, `style_case`,
    `style_attribute_no_conflict`, `duplicate_iff`
  * attach.component.sequence: `attach_component_sequence`
  * use.sequence, class.sequence, style.sequence, attach.element.sequence (acceptance; the value is
    in SvelteRender/Pkg14ElementDirectives01.lean): `directive_sequence_accepted`,
    `attach_sequence_accepted`

  `mem_check_iff` is the complete statement for the five codes of
  `Pkg14ElementDirectives01Clean.watched`, in both directions, for every component, all options and
  all answers of the oracles. `InTemplate` (package 15-components-02) says that an element occurs
  anywhere in the template and does not mention the walk of the model.
-/
import SvelteStatic.Pkg15Components02
import SvelteStatic.Pkg14ElementDirectives01Clean

namespace SvelteStatic.Pkg14ElementDirectives01

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate ComponentLike OtherDirective DistinctItems itemSpan
  Unparenthesized mem_fragVisits_iff form_beq mem_ite mem_dirs)

/-! ## The notions of the requirements -/

/-- A **single expression value** (sec-element-directives-terminology): an expression value
    `{expr}`, or a quoted value consisting of exactly one expression chunk. -/
def SingleExpression (v : AttrValue) : Prop := ∃ ex sp, v.chunkList = [.expression ex sp]

/-- The value contains a text chunk (use.value.invalid, class.value.invalid: also the empty quoted
    value and the value `/`, which are lists of one text chunk, sec-attributes-syntax). -/
def HasText (v : AttrValue) : Prop := ∃ raw data sp, Chunk.text raw data sp ∈ v.chunkList

/-- style.modifier.invalid: "more than one modifier, or a modifier other than `important`
    (including an empty modifier)". -/
def BadStyleModifiers (ms : List String) : Prop := ms.length > 1 ∨ ∃ m ∈ ms, m ≠ "important"

/-- The kinds of directives whose expression cannot suspend (async.enable.illegal-directive;
    use.await). -/
def AwaitForbidden (k : DirectiveKind) : Prop :=
  k = .use ∨ k = .transition ∨ k = .in_ ∨ k = .out ∨ k = .animate ∨ k = .bind

/-- `ex` is an expression of the item: of an attach tag, or of a directive whose expression cannot
    suspend (use.await, attach.await). -/
def AwaitPosition (i : AttrItem) (ex : Js) : Prop :=
  (∃ sp, i = .attach ex sp) ∨ ∃ d v, i = .directive d ∧ AwaitForbidden d.kind ∧ d.value = some v ∧
    ex ∈ valueExprs v

/-- A function binding whose getter or setter is an arrow function with an `await` directly in its
    body (async.enable.illegal-directive, bind.early.await), the rest of the rule. -/
def ArrowAwait (syn : JsSyntax) (st : JsStatic) (i : AttrItem) (sp : Span) : Prop :=
  ∃ d ex ops, i = .directive d ∧ d.kind = .bind ∧ d.value.bind (·.singleExpression?) = some ex ∧
    syn.shape (eraseTs syn ex) = .sequence ops ∧
    (∃ o ∈ ops, st.arrowBodyAwait
      (Ctx.arrowOperand ⟨syn, st, {}, default, .runes, [], [], [], []⟩ o) = true) ∧ ex.span = sp

/-- An attribute or `bind:` directive named `n`, other than `this` (attr.duplicate). -/
def Plain (i : AttrItem) (n : String) : Prop :=
  n ≠ "this" ∧ ((∃ a, i = .attribute a ∧ a.name = n) ∨
    ∃ d, i = .directive d ∧ d.kind = .bind ∧ d.name = n)

/-- Two items that attr.duplicate compares and that have the same name (attr.duplicate,
    style.duplicate): two attributes or `bind:` directives with one name other than `this`, two
    `class:` directives with one name other than `this`, or two `style:` directives with one name
    other than `this`. The names are compared as Strings, so case-sensitively. -/
inductive SameKey : AttrItem → AttrItem → Prop where
  | plain {i i' : AttrItem} {n : String} : Plain i n → Plain i' n → SameKey i i'
  | class_ {d d' : Directive} : d.kind = .class_ → d'.kind = .class_ → d.name = d'.name →
      d.name ≠ "this" →
      SameKey (.directive d) (.directive d')
  | style {d d' : Directive} : d.kind = .style → d'.kind = .style → d.name = d'.name →
      d.name ≠ "this" →
      SameKey (.directive d) (.directive d')

/-- The item `i` of the start tag of `e` repeats the name of an item before it (attr.duplicate,
    style.duplicate). -/
def Repeats (e : Element) (i : AttrItem) : Prop :=
  ∃ l r, e.attributes = l ++ i :: r ∧ ∃ i' ∈ l, SameKey i' i

/-- A top-level `script` or `style` start tag repeats an attribute name at `sp`
    (source.static-attribute.duplicate). -/
def StaticRepeats (c : Component) (sp : Span) : Prop :=
  ∃ as ∈ c.scripts.map (·.attributes) ++ c.styles.map (·.attributes),
    ∃ l a r, as = l ++ a :: r ∧ a.span = sp ∧ ∃ a' ∈ l, a'.name = a.name

/-! ## Facts about values and modifiers -/

theorem singleExpression_iff (v : AttrValue) (ex : Js) :
    v.singleExpression? = some ex ↔ ∃ sp, v.chunkList = [.expression ex sp] := by
  unfold AttrValue.singleExpression? AttrValue.chunkList
  split
  · simp
  · simp
  · rename_i h1 h2
    constructor
    · intro h; cases h
    · rintro ⟨sp, h⟩
      cases v with
      | boolean => cases h
      | expression e s p => exact (h1 e s p rfl).elim
      | chunks q cs => simp only at h; subst h; exact (h2 q ex sp rfl).elim

theorem isNone_iff_notSingle (v : AttrValue) :
    v.singleExpression?.isNone = true ↔ ¬ SingleExpression v := by
  rw [Option.isNone_iff_eq_none]
  constructor
  · rintro h ⟨ex, sp, hv⟩
    rw [(singleExpression_iff v ex).mpr ⟨sp, hv⟩] at h; cases h
  · intro h
    cases hs : v.singleExpression? with
    | none => rfl
    | some ex =>
      obtain ⟨sp, hv⟩ := (singleExpression_iff v ex).mp hs
      exact (h ⟨ex, sp, hv⟩).elim

/-- **use.value.invalid, class.value.invalid**: for a value that has a chunk (every value of a
    source text has one, sec-attributes-syntax), "not a single expression value" is "a value
    containing a text chunk or a value with more than one chunk". -/
theorem notSingle_iff (v : AttrValue) (hv : v.chunkList ≠ []) :
    ¬ SingleExpression v ↔ HasText v ∨ v.chunkList.length > 1 := by
  unfold SingleExpression HasText
  match h : v.chunkList with
  | [] => exact (hv h).elim
  | [.text r d sp] => simp
  | [.expression e sp] => simp
  | a :: b :: l => simp

theorem badStyleModifiers_iff (ms : List String) :
    BadStyleModifiers ms ↔ ¬ (ms = [] ∨ ms = ["important"]) := by
  unfold BadStyleModifiers
  match ms with
  | [] => simp
  | [m] => simp
  | m :: m' :: ms => simp

/-! ## The rules of one element -/

/-- The diagnostics with a watched code that the rules of one element give, by the item of its
    start tag that causes them (sec-use-directive-early-errors, sec-class-directive-early-errors,
    sec-style-directive-early-errors). -/
inductive Reported (e : Element) : Diagnostic → Prop where
  /-- use.name.missing, class.name.missing, style.name.missing -/
  | name {d : Directive} : .directive d ∈ e.attributes → d.name = "" →
      Reported e (diag .directive_missing_name d.span)
  /-- use.value.invalid, class.value.invalid -/
  | value {d : Directive} : .directive d ∈ e.attributes → Ctx.invalidDirectiveValue d = true →
      Reported e (diag .directive_invalid_value d.span)
  /-- style.modifier.invalid -/
  | modifier {d : Directive} : .directive d ∈ e.attributes → d.kind = .style →
      BadStyleModifiers d.modifiers → Reported e (diag .style_directive_invalid_modifier d.span)

theorem kind_beq (a b : DirectiveKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem styleTest_iff (ms : List String) :
    (decide (ms.length > 1) || ms.any (· != "important")) = true ↔ BadStyleModifiers ms := by
  simp [BadStyleModifiers]

/-- The rules of the directives of one element (`Ctx.directiveDiags`), both directions. -/
theorem mem_directiveDiags_iff (e : Element) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ Ctx.directiveDiags e ↔
      (∃ dr, .directive dr ∈ e.attributes ∧ dr.name = "" ∧
        d = diag .directive_missing_name dr.span) ∨
      ∃ dr, .directive dr ∈ e.attributes ∧ Ctx.invalidDirectiveValue dr = true ∧
        d = diag .directive_invalid_value dr.span := by
  unfold Ctx.directiveDiags
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | directive dr =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨hn, rfl⟩ := mem_ite.mp h
          exact .inl ⟨dr, hi, by simpa using hn, rfl⟩
        · obtain ⟨hn, rfl⟩ := mem_ite.mp h
          exact .inr ⟨dr, hi, hn, rfl⟩
      · have hc : Clean (if dr.kind == .on && Ctx.isRegularLike e then
            (if dr.modifiers.any (fun m => !Ctx.eventModifiers.contains m) then
              [diag .event_handler_invalid_modifier dr.span] else []) ++
            (if dr.modifiers.contains "passive" &&
                (dr.modifiers.contains "preventDefault" || dr.modifiers.contains "nonpassive") then
              [diag .event_handler_invalid_modifier_combination dr.span] else [])
           else []) := by clean
        have := hc d h; rw [hw] at this; cases this
    | _ => cases h
  · rintro (⟨dr, hi, hn, rfl⟩ | ⟨dr, hi, hn, rfl⟩)
    · exact ⟨_, hi, List.mem_append_left _ (List.mem_append_left _ (mem_ite.mpr ⟨by simp [hn], rfl⟩))⟩
    · exact ⟨_, hi, List.mem_append_left _ (List.mem_append_right _ (mem_ite.mpr ⟨hn, rfl⟩))⟩

/-- **The rules of one element, both directions**: a diagnostic with a watched code is among those
    of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔ Reported e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hleg := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no hleg hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · rcases (mem_directiveDiags_iff e d hw).mp hd with ⟨dr, hi, hn, rfl⟩ | ⟨dr, hi, hn, rfl⟩
      · exact .name hi hn
      · exact .value hi hn
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    · exact (no (by clean) hd).elim
    · obtain ⟨dr, hdr, h⟩ := List.mem_filterMap.mp hd
      split at h
      · rename_i hc
        cases h
        rw [Bool.and_eq_true, kind_beq, styleTest_iff] at hc
        exact .modifier (mem_dirs.mp hdr) hc.1 hc.2
      · cases h
  · intro h
    cases h with
    | @name dr hi hn =>
      exact List.mem_append_left _ (List.mem_append_right _
        ((mem_directiveDiags_iff e _ hw).mpr (.inl ⟨dr, hi, hn, rfl⟩)))
    | @value dr hi hn =>
      exact List.mem_append_left _ (List.mem_append_right _
        ((mem_directiveDiags_iff e _ hw).mpr (.inr ⟨dr, hi, hn, rfl⟩)))
    | @modifier dr hi hk hm =>
      iterate 8 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨dr, mem_dirs.mpr hi, ?_⟩)
      rw [ite_eq_left]
      rw [Bool.and_eq_true, kind_beq, styleTest_iff]
      exact ⟨hk, hm⟩

/-! ## Await -/

theorem arrowOperand_eq (x : Ctx) (o : Js) :
    x.arrowOperand o = Ctx.arrowOperand ⟨x.syn, x.st, {}, default, .runes, [], [], [], []⟩ o := rfl

theorem mem_binds_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Directive) :
    (∃ b ∈ (mkCtx syn st o c).binds, b.d = d) ↔
      ∃ e, InTemplate c e ∧ .directive d ∈ e.attributes ∧ d.kind = .bind := by
  unfold Ctx.binds
  simp only [List.mem_flatMap, mkCtx]
  constructor
  · rintro ⟨b, ⟨v, hv, n, hn, hb⟩, rfl⟩
    cases n with
    | element e =>
      obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hb
      cases i with
      | directive d =>
        dsimp only at h
        split at h
        · rename_i hk
          cases h
          exact ⟨e, (mem_fragVisits_iff st c e).mp ⟨v, hv, hn⟩, hi, (kind_beq _ _).mp hk⟩
        · cases h
      | _ => cases h
    | _ => cases hb
  · rintro ⟨e, he, hi, hk⟩
    obtain ⟨v, hv, hn⟩ := (mem_fragVisits_iff st c e).mpr he
    refine ⟨⟨d, v.env, v.ancestors, e⟩, ⟨v, hv, _, hn, ?_⟩, rfl⟩
    refine List.mem_filterMap.mpr ⟨_, hi, ?_⟩
    simp only [hk]; rfl

/-- The fragments of a node other than an element are not those of a directive or attach tag. -/
theorem nodeFrags_role (st : JsStatic) (env : Env) (anc : List Anc) (n : Node)
    (hn : ∀ e, n ≠ .element e) :
    ∀ g ∈ nodeFrags st env anc n, g.role ≠ .attach ∧ ∀ k m, g.role ≠ .directive k m := by
  intro g hg
  cases n with
  | element e => exact (hn e rfl).elim
  | awaitBlock b =>
    simp only [nodeFrags, List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | h) | h
    · exact ⟨by simp, by simp⟩
    · cases hc : b.thenClause with
      | none => rw [hc] at h; cases h
      | some cl =>
        rw [hc] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨by simp, by simp⟩
    · cases hc : b.catchClause with
      | none => rw [hc] at h; cases h
      | some cl =>
        rw [hc] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨by simp, by simp⟩
  | eachBlock b =>
    simp only [nodeFrags, List.mem_append, List.mem_singleton, List.mem_map] at hg
    rcases hg with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact ⟨by simp, by simp⟩
  | ifBlock b =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by simp, by simp⟩
  | debugTag b =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by simp, by simp⟩
  | constTag t =>
    simp only [nodeFrags, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨by simp, by simp⟩
  | text _ => cases hg
  | comment _ => cases hg
  | expressionTag _ => cases List.mem_singleton.mp hg; exact ⟨by simp, by simp⟩
  | keyBlock _ => cases List.mem_singleton.mp hg; exact ⟨by simp, by simp⟩
  | snippetBlock _ => cases List.mem_singleton.mp hg; exact ⟨by simp, by simp⟩
  | htmlTag _ => cases List.mem_singleton.mp hg; exact ⟨by simp, by simp⟩
  | renderTag _ => cases List.mem_singleton.mp hg; exact ⟨by simp, by simp⟩
  | declarationTag _ => cases List.mem_singleton.mp hg; exact ⟨by simp, by simp⟩

/-- The expression fragments of the items of the start tags of the template with a role that
    `await` is forbidden in (async.enable.illegal-directive) are those of `AwaitPosition`. -/
theorem mem_forbidden_frags (st : JsStatic) (c : Component) (ex : Js) :
    (∃ f ∈ fragOccs st c, f.place = .template ∧ f.js = ex ∧
      (f.role = .attach ∨ ∃ k n, f.role = .directive k n ∧ AwaitForbidden k)) ↔
      ∃ e, InTemplate c e ∧ ∃ i ∈ e.attributes, AwaitPosition i ex := by
  constructor
  · rintro ⟨f, hf, hp, rfl, hr⟩
    simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
    rcases hf with (⟨it, _, rfl⟩ | ⟨it, _, rfl⟩) | ⟨v, hv, n, hn, hf⟩
    · cases hp
    · cases hp
    · cases n with
      | element e =>
        obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hf
        refine ⟨e, (mem_fragVisits_iff st c e).mp ⟨v, hv, hn⟩, i, hi, ?_⟩
        cases i with
        | «attribute» a =>
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
          rcases hr with hr | ⟨_, _, hr, _⟩ <;> cases hr
        | spread x sp =>
          rw [attrFrags, List.mem_singleton] at h; subst h
          rcases hr with hr | ⟨_, _, hr, _⟩ <;> cases hr
        | attach x sp =>
          rw [attrFrags, List.mem_singleton] at h; subst h
          exact .inl ⟨sp, rfl⟩
        | directive d =>
          unfold attrFrags at h
          dsimp only at h
          split at h
          · cases h
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
            rcases hr with hr | ⟨k, n, hr, hk⟩
            · cases hr
            · cases hr
              cases hv : d.value with
              | none => rw [hv] at hx; cases hx
              | some w => rw [hv] at hx; exact .inr ⟨d, w, rfl, hk, hv, hx⟩
      | _ =>
        obtain ⟨h1, h2⟩ := nodeFrags_role st v.env v.ancestors _ (fun e h => by cases h) f hf
        rcases hr with hr | ⟨k, n, hr, _⟩
        · exact (h1 hr).elim
        · exact (h2 k n hr).elim
  · rintro ⟨e, he, i, hi, hpos⟩
    obtain ⟨v, hv, hn⟩ := (mem_fragVisits_iff st c e).mpr he
    have mem : ∀ f ∈ attrFrags v.env v.ancestors i, f ∈ fragOccs st c := by
      intro f hf
      simp only [fragOccs, List.mem_append, List.mem_flatMap]
      exact .inr ⟨v, hv, _, hn, List.mem_flatMap.mpr ⟨i, hi, hf⟩⟩
    rcases hpos with ⟨sp, rfl⟩ | ⟨d, w, rfl, hk, hw, hx⟩
    · exact ⟨_, mem _ (List.mem_singleton.mpr rfl), rfl, rfl, .inl rfl⟩
    · refine ⟨⟨ex, v.env, .template, .directive d.kind d.name, v.ancestors⟩, mem _ ?_, rfl, rfl,
        .inr ⟨_, _, rfl, hk⟩⟩
      unfold attrFrags
      have hl : (d.kind == .let_) = false := by
        rw [← Bool.not_eq_true, kind_beq]
        rintro h; rw [h] at hk; simp [AwaitForbidden] at hk
      simp only [hl, Bool.false_eq_true, ↓reduceIte, hw, Option.elim]
      exact List.mem_map.mpr ⟨ex, hx, rfl⟩

/-- **async.enable.illegal-directive, both directions**, for the rule `checkAwait`. -/
theorem mem_checkAwait_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ (mkCtx syn st o c).checkAwait ↔ o.experimentalAsync = true ∧
      ∃ e, InTemplate c e ∧ ∃ i ∈ e.attributes,
        (∃ ex, AwaitPosition i ex ∧ syn.topLevelAwait ex = true ∧
          d = diag .illegal_await_expression ex.span) ∨
        ∃ sp, ArrowAwait syn st i sp ∧ d = diag .illegal_await_expression sp := by
  have harrow : ∀ sp, (∃ b ∈ (mkCtx syn st o c).binds,
      (b.d.value.bind (·.singleExpression?)).bind (fun e =>
        match syn.shape (eraseTs syn e) with
        | .sequence ops =>
          if ops.any (fun p => st.arrowBodyAwait ((mkCtx syn st o c).arrowOperand p)) then
            some e.span else none
        | _ => none) = some sp) ↔
      ∃ e, InTemplate c e ∧ ∃ i ∈ e.attributes, ArrowAwait syn st i sp := by
    intro sp
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨e, he, hi, hk⟩ := (mem_binds_iff syn st o c b.d).mp ⟨b, hb, rfl⟩
      obtain ⟨ex, hex, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i ops hs
        split at h
        · rename_i ha
          cases h
          exact ⟨e, he, _, hi, b.d, ex, ops, rfl, hk, hex, hs, List.any_eq_true.mp ha, rfl⟩
        · cases h
      · cases h
    · rintro ⟨e, he, i, hi, d, ex, ops, rfl, hk, hex, hs, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (mem_binds_iff syn st o c d).mpr ⟨e, he, hi, hk⟩
      refine ⟨b, hb, Option.bind_eq_some_iff.mpr ⟨ex, hex, ?_⟩⟩
      simp only [hs]
      rw [ite_eq_left]
      exact List.any_eq_true.mpr ha
  unfold Ctx.checkAwait
  dsimp only
  cases ho : o.experimentalAsync with
  | false =>
    have hc : (!(mkCtx syn st o c).opts.experimentalAsync) = true := by simp [mkCtx, ho]
    rw [ite_eq_left hc]
    simp only [Bool.false_eq_true, false_and, iff_false]
    intro h
    obtain ⟨sp, _, rfl⟩ := List.mem_map.mp h
    cases hw
  | true =>
    have hc : ¬ (!(mkCtx syn st o c).opts.experimentalAsync) = true := by simp [mkCtx, ho]
    rw [ite_eq_right hc]
    simp only [true_and]
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · split at h
          · obtain ⟨sp, _, rfl⟩ := List.mem_map.mp h; cases hw
          · cases h
        · obtain ⟨f, hf, h⟩ := List.mem_filterMap.mp h
          obtain ⟨hf, hp⟩ := List.mem_filter.mp hf
          rw [Bool.and_eq_true] at hp
          have hpl : f.place = .template := by
            have h1 := hp.1; revert h1; cases f.place <;> first | (intro _; rfl) | (intro h; cases h)
          have hr : (f.role = .attach ∨ ∃ k n, f.role = .directive k n ∧ AwaitForbidden k) ∧
              d = diag .illegal_await_expression f.js.span := by
            split at h <;> first
              | (cases h; done)
              | (rename_i hr; cases h; refine ⟨?_, rfl⟩
                 first
                   | exact .inl hr
                   | exact .inr ⟨_, _, hr, by simp [AwaitForbidden]⟩)
          obtain ⟨e, he, i, hi, hpos⟩ := (mem_forbidden_frags st c f.js).mp ⟨f, hf, hpl, rfl, hr.1⟩
          exact ⟨e, he, i, hi, .inl ⟨_, hpos, hp.2, hr.2⟩⟩
      · obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp h
        obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp hsp
        obtain ⟨e, he, i, hi, ha⟩ := (harrow sp).mp ⟨b, hb, h⟩
        exact ⟨e, he, i, hi, .inr ⟨sp, ha, rfl⟩⟩
    · rintro ⟨e, he, i, hi, ⟨ex, hpos, ht, rfl⟩ | ⟨sp, ha, rfl⟩⟩
      · obtain ⟨f, hf, hpl, rfl, hr⟩ := (mem_forbidden_frags st c ex).mpr ⟨e, he, i, hi, hpos⟩
        refine List.mem_append_left _ (List.mem_append_right _
          (List.mem_filterMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩))
        · rw [Bool.and_eq_true]; refine ⟨?_, ht⟩
          rw [hpl]
          rcases hr with hr | ⟨k, n, hr, _⟩ <;> rw [hr] <;> rfl
        · rcases hr with hr | ⟨k, n, hr, hk⟩
          · simp only [hr]
          · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hr]
      · obtain ⟨b, hb, h⟩ := (harrow sp).mpr ⟨e, he, i, hi, ha⟩
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨sp, List.mem_filterMap.mpr ⟨b, hb, h⟩, rfl⟩)

/-! ## Duplicate names -/

/-- What two compared keys say about the items (attr.duplicate). -/
theorem sameKey_iff (i i' : AttrItem) :
    SameKey i i' ↔ ∃ a b, Ctx.attrKey i = some a ∧ Ctx.attrKey i' = some b ∧
      (a.1 == b.1 && a.2.1 == b.2.1) = true := by
  have plain : ∀ j n, Plain j n → Ctx.attrKey j = some (0, n, itemSpan j) := by
    rintro j n ⟨hn, ⟨a, rfl, rfl⟩ | ⟨d, rfl, hk, rfl⟩⟩
    · simp [Ctx.attrKey, hn, itemSpan]
    · simp [Ctx.attrKey, hn, hk, itemSpan]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h', hn, ht⟩ | ⟨h, h', hn, ht⟩)
    · exact ⟨_, _, plain _ _ h, plain _ _ h', by simp⟩
    · rename_i d d'
      exact ⟨(1, d.name, d.span), (1, d'.name, d'.span), by simp [Ctx.attrKey, h, ht],
        by simp [Ctx.attrKey, h', hn ▸ ht], by simp [hn]⟩
    · rename_i d d'
      exact ⟨(2, d.name, d.span), (2, d'.name, d'.span), by simp [Ctx.attrKey, h, ht],
        by simp [Ctx.attrKey, h', hn ▸ ht], by simp [hn]⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    have inv : ∀ j k, Ctx.attrKey j = some k → (k.1 = 0 ∧ Plain j k.2.1) ∨
        (∃ d, j = .directive d ∧ k.1 = 1 ∧ d.kind = .class_ ∧ d.name = k.2.1 ∧ d.name ≠ "this") ∨
        ∃ d, j = .directive d ∧ k.1 = 2 ∧ d.kind = .style ∧ d.name = k.2.1 ∧ d.name ≠ "this" := by
      intro j k h
      cases j with
      | «attribute» a =>
        simp only [Ctx.attrKey] at h
        split at h
        · cases h
        · rename_i hn; cases h; exact .inl ⟨rfl, by simpa using hn, .inl ⟨a, rfl, rfl⟩⟩
      | directive d =>
        simp only [Ctx.attrKey] at h
        split at h
        · rename_i hk
          split at h
          · cases h
          · rename_i hn; cases h; exact .inl ⟨rfl, by simpa using hn, .inr ⟨d, rfl, hk, rfl⟩⟩
        · rename_i hk
          split at h
          · cases h
          · rename_i hn; cases h; exact .inr (.inl ⟨d, rfl, rfl, hk, rfl, by simpa using hn⟩)
        · rename_i hk
          split at h
          · cases h
          · rename_i hn; cases h; exact .inr (.inr ⟨d, rfl, rfl, hk, rfl, by simpa using hn⟩)
        · cases h
      | spread _ _ => cases h
      | attach _ _ => cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨h1, h2⟩ := hab
    rcases inv _ _ ha with ⟨e, p⟩ | ⟨d, rfl, e, k, n, nt⟩ | ⟨d, rfl, e, k, n, nt⟩ <;>
    rcases inv _ _ hb with ⟨e', p'⟩ | ⟨d', rfl, e', k', n', _⟩ | ⟨d', rfl, e', k', n', _⟩ <;>
    first
      | (exfalso; omega)
      | exact .plain p (h2 ▸ p')
      | exact .class_ k k' (by rw [n, n', h2]) nt
      | exact .style k k' (by rw [n, n', h2]) nt

theorem attrKey_span {i : AttrItem} {k : Nat × String × Span} (h : Ctx.attrKey i = some k) :
    k.2.2 = itemSpan i := by
  cases i with
  | «attribute» a => simp only [Ctx.attrKey] at h; split at h <;> cases h; rfl
  | directive d =>
    simp only [Ctx.attrKey] at h
    split at h
    all_goals first
      | (split at h <;> cases h; rfl)
      | cases h
  | spread _ _ => cases h
  | attach _ _ => cases h

theorem filterMap_split {α β : Type} (f : α → Option β) {b : β} : ∀ {l : List α} {l₁ l₂ : List β},
    l.filterMap f = l₁ ++ b :: l₂ →
      ∃ m a r, l = m ++ a :: r ∧ m.filterMap f = l₁ ∧ f a = some b
  | [], l₁, l₂, h => by simp at h
  | a :: l, l₁, l₂, h => by
    cases ha : f a with
    | none =>
      rw [List.filterMap_cons_none ha] at h
      obtain ⟨m, x, r, rfl, hm, hx⟩ := filterMap_split f h
      exact ⟨a :: m, x, r, rfl, by rw [List.filterMap_cons_none ha, hm], hx⟩
    | some y =>
      rw [List.filterMap_cons_some ha] at h
      cases l₁ with
      | nil => cases h; exact ⟨[], a, l, rfl, rfl, ha⟩
      | cons z l₁ =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨m, x, r, rfl, hm, hx⟩ := filterMap_split f h
        exact ⟨a :: m, x, r, rfl, by rw [List.filterMap_cons_some ha, hm], hx⟩

/-- **attr.duplicate, style.duplicate, both directions**, for one start tag: the spans of the
    items that an item before them has the name of. -/
theorem mem_laterDuplicates_iff (e : Element) (sp : Span) :
    sp ∈ Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) ↔
      ∃ i, Repeats e i ∧ itemSpan i = sp := by
  unfold Ctx.laterDuplicates
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨l₁, l₂, hl, a, ha, hr⟩ := (mem_laterDups _ _ _ _).mp hk
    obtain ⟨m, i, r, he, hm, hi⟩ := filterMap_split _ hl
    rw [List.nil_append, ← hm] at ha
    obtain ⟨i', hi', hka⟩ := List.mem_filterMap.mp ha
    exact ⟨i, ⟨m, r, he, i', hi', (sameKey_iff _ _).mpr ⟨a, k, hka, hi, hr⟩⟩, (attrKey_span hi).symm⟩
  · rintro ⟨i, ⟨l, r, he, i', hi', hs⟩, rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (sameKey_iff _ _).mp hs
    refine ⟨b, (mem_laterDups _ _ _ _).mpr
      ⟨l.filterMap Ctx.attrKey, r.filterMap Ctx.attrKey, ?_, a, ?_, hab⟩, attrKey_span hb⟩
    · rw [he, List.filterMap_append, List.filterMap_cons_some hb]
    · exact List.mem_filterMap.mpr ⟨i', hi', ha⟩

/-- The rule `checkAttributeDuplicates`, both directions. -/
theorem mem_checkAttributeDuplicates_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (d : Diagnostic) :
    d ∈ (mkCtx syn st o c).checkAttributeDuplicates ↔
      (∃ e, (InTemplate c e ∨ e ∈ c.options) ∧ ∃ i, Repeats e i ∧
        d = diag .attribute_duplicate (itemSpan i)) ∨
      ∃ sp, StaticRepeats c sp ∧ d = diag .attribute_duplicate sp := by
  have hel : ∀ e, e ∈ (fragVisits st c).flatMap (fun v => v.nodes.filterMap (fun
      | .element e => some e
      | _ => none)) ↔ InTemplate c e := by
    intro e
    rw [← mem_fragVisits_iff st c e, List.mem_flatMap]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨n, hn, h⟩
      cases n <;> cases h
      exact hn
    · intro h; exact ⟨_, h, rfl⟩
  unfold Ctx.checkAttributeDuplicates
  dsimp only [mkCtx]
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · rw [List.mem_map]
    constructor
    · rintro ⟨sp, hsp, rfl⟩
      obtain ⟨e, he, hsp⟩ := List.mem_flatMap.mp hsp
      obtain ⟨i, hi, rfl⟩ := (mem_laterDuplicates_iff e sp).mp hsp
      exact ⟨e, (List.mem_append.mp he).imp (hel e).mp id, i, hi, rfl⟩
    · rintro ⟨e, he, i, hi, rfl⟩
      exact ⟨_, List.mem_flatMap.mpr ⟨e, List.mem_append.mpr (he.imp (hel e).mpr id),
        (mem_laterDuplicates_iff e _).mpr ⟨i, hi, rfl⟩⟩, rfl⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨sp, hsp, rfl⟩
      refine ⟨sp, ?_, rfl⟩
      obtain ⟨as, has, hsp⟩ := List.mem_flatMap.mp hsp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsp
      obtain ⟨l₁, l₂, hl, a, ha, hr⟩ := (mem_laterDups _ _ _ _).mp hk
      rw [← List.filterMap_eq_map] at hl
      obtain ⟨m, i, r, he, hm, hi⟩ := filterMap_split _ hl
      rw [List.nil_append, ← hm] at ha
      obtain ⟨i', hi', hka⟩ := List.mem_filterMap.mp ha
      cases hi; cases hka
      exact ⟨as, has, m, i, r, he, rfl, i', hi', by simpa using hr⟩
    · rintro ⟨sp, ⟨as, has, l, a, r, he, rfl, a', ha', hn⟩, rfl⟩
      refine ⟨_, List.mem_flatMap.mpr ⟨as, has, List.mem_map.mpr
        ⟨(0, a.name, a.span), (mem_laterDups _ _ _ _).mpr
          ⟨l.map (fun a => (0, a.name, a.span)), r.map (fun a => (0, a.name, a.span)), ?_,
            (0, a'.name, a'.span), ?_, by simp [hn]⟩, rfl⟩⟩, rfl⟩
      · rw [he]; simp
      · exact List.mem_map.mpr ⟨a', ha', rfl⟩

/-! ## From the rules to `check` -/

/-- The diagnostics with a watched code that `check` gives, by the item of a start tag that causes
    them (sec-element-directives and the other clauses that use these codes). It does not depend
    on the mode. -/
inductive Rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    Diagnostic → Prop where
  | item {e : Element} {d : Diagnostic} : InTemplate c e → Reported e d → Rejected syn st o c d
  /-- use.await, attach.await, async.enable.illegal-directive -/
  | await {e : Element} {i : AttrItem} {ex : Js} : o.experimentalAsync = true → InTemplate c e →
      i ∈ e.attributes → AwaitPosition i ex → syn.topLevelAwait ex = true →
      Rejected syn st o c (diag .illegal_await_expression ex.span)
  /-- bind.early.await -/
  | arrow {e : Element} {i : AttrItem} {sp : Span} : o.experimentalAsync = true → InTemplate c e →
      i ∈ e.attributes → ArrowAwait syn st i sp →
      Rejected syn st o c (diag .illegal_await_expression sp)
  /-- a directive of `<svelte:options>` without a name (sec-svelte-options) -/
  | optionName {e : Element} {d : Directive} : e ∈ c.options → .directive d ∈ e.attributes →
      d.name = "" → Rejected syn st o c (diag .directive_missing_name d.span)
  /-- a directive of `<svelte:options>` with an invalid value (sec-svelte-options) -/
  | optionValue {e : Element} {d : Directive} : e ∈ c.options → .directive d ∈ e.attributes →
      Ctx.invalidDirectiveValue d = true →
      Rejected syn st o c (diag .directive_invalid_value d.span)
  /-- style.duplicate, attr.duplicate -/
  | duplicate {e : Element} {i : AttrItem} : (InTemplate c e ∨ e ∈ c.options) → Repeats e i →
      Rejected syn st o c (diag .attribute_duplicate (itemSpan i))
  /-- source.static-attribute.duplicate -/
  | static {sp : Span} : StaticRepeats c sp → Rejected syn st o c (diag .attribute_duplicate sp)

theorem severity_of_watched {d : Diagnostic} (hw : watched d.code = true) :
    d.severity = .error := by
  unfold Diagnostic.severity
  cases h : d.code <;> rw [h] at hw <;> first | rfl | (cases hw; done)

/-- The rules for the directives of `<svelte:options>` elements (`Ctx.checkOptionsElement`,
    sec-svelte-options) on the watched codes: the name and the value of a directive. -/
theorem mem_checkOptionsElement_iff (x : Ctx) (y : Diagnostic) (hw : watched y.code = true) :
    y ∈ x.checkOptionsElement ↔ ∃ e ∈ x.c.options, ∃ d, .directive d ∈ e.attributes ∧
      ((d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
       (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span)) := by
  have no : ∀ {l : List Diagnostic}, Clean l → y ∈ l → False := fun h hd => by
    have := h y hd; rw [hw] at this; cases this
  have key : ∀ d : Directive, y ∈ (if d.name.isEmpty then [diag .directive_missing_name d.span] else []) ++
      (if Ctx.invalidDirectiveValue d then [diag .directive_invalid_value d.span] else []) ↔
      (d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
       (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span) := by
    intro d
    rw [List.mem_append]
    refine or_congr ?_ ?_
    · by_cases h : d.name = "" <;> simp [h, String.isEmpty_iff]
    · by_cases h : Ctx.invalidDirectiveValue d = true <;> simp [h]
  unfold Ctx.checkOptionsElement
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, i, hi, h⟩
    refine ⟨e, he, ?_⟩
    split at h
    · exact (no (by clean) h).elim
    · exact (no (by clean) h).elim
    · exact (no (by clean) h).elim
    · rename_i d
      rcases List.mem_append.mp h with h | h
      · exact ⟨d, hi, (key d).mp h⟩
      · exact (no (by clean) h).elim
  · rintro ⟨e, he, d, hd, h⟩
    exact ⟨e, he, _, hd, List.mem_append_left _ ((key d).mpr h)⟩

theorem mem_base_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (refs : List RefOcc) (mode : Mode) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ Ctx.base { mkCtx syn st o c with refs := refs, mode := mode } ↔ Rejected syn st o c d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  generalize hx : ({ mkCtx syn st o c with refs := refs, mode := mode } : Ctx) = x
  have hv : x.visits = fragVisits st c := by subst hx; rfl
  have hc : x.c = c := by subst hx; rfl
  have hawait : d ∈ x.checkAwait ↔ d ∈ (mkCtx syn st o c).checkAwait := by
    subst hx
    unfold Ctx.checkAwait
    dsimp only
    split
    · exact Iff.rfl
    · simp only [List.mem_append]
      refine or_congr (or_congr ?_ Iff.rfl) Iff.rfl
      constructor <;> intro h <;> exfalso <;> revert h
      all_goals
        intro h
        split at h
        · obtain ⟨sp, _, rfl⟩ := List.mem_map.mp h; cases hw
        · cases h
  have hdup : x.checkAttributeDuplicates = (mkCtx syn st o c).checkAttributeDuplicates := by
    subst hx; rfl
  have hfrag : d ∈ x.visits.flatMap x.fragmentDiags ↔ ∃ e, InTemplate c e ∧ Reported e d := by
    rw [List.mem_flatMap, hv]
    constructor
    · rintro ⟨v, hv, h⟩
      unfold Ctx.fragmentDiags at h
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
        have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
        cases n with
        | element e =>
          exact ⟨e, (mem_fragVisits_iff st c e).mp ⟨v, hv, hn'⟩,
            (mem_elementDiags_iff x v _ e d hw).mp h⟩
        | _ => exact (no (by dsimp only; clean) h).elim
      · exact (no (by clean) h).elim
    · rintro ⟨e, he, h⟩
      obtain ⟨v, hv, he⟩ := (mem_fragVisits_iff st c e).mpr he
      refine ⟨v, hv, ?_⟩
      unfold Ctx.fragmentDiags
      refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
      obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp he
      refine ⟨(.element e, i), ?_, (mem_elementDiags_iff x v _ e d hw).mpr h⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp only [List.getElem?_eq_getElem hi, hg]
  have h1 : d ∈ x.base ↔ d ∈ x.checkAwait ∨ d ∈ x.visits.flatMap x.fragmentDiags ∨
      d ∈ x.checkAttributeDuplicates ∨ d ∈ x.checkOptionsElement := by
    simp only [Ctx.base, Ctx.checkTemplate, List.mem_append]
    constructor
    · intro h
      rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        (h | h)) | h) | h) | h) | h) | h
      · exact (no (clean_checkDuplicates x) h).elim
      · exact (no (clean_checkDollarNames x) h).elim
      · exact (no (clean_checkGlobalRefs x) h).elim
      · exact (no (clean_checkArguments x) h).elim
      · exact (no (clean_checkStores x) h).elim
      · exact (no (clean_checkDollarSnippets x) h).elim
      · exact (no (clean_checkImportsExports x) h).elim
      · exact (no (clean_checkMode x) h).elim
      · exact (no (clean_checkBinds x) h).elim
      · exact .inl h
      · exact (no (clean_checkRunes x) h).elim
      · exact (no (clean_checkProps x) h).elim
      · exact (no (clean_checkAssignments x) h).elim
      · exact .inr (.inl h)
      · exact (no (clean_checkComponentWide x) h).elim
      · exact (no (clean_checkScriptWarnings x) h).elim
      · exact (no (clean_checkNonReactive x) h).elim
      · exact (no (clean_checkLegacy x) h).elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · rintro (h | h | h | h) <;> simp only [h, true_or, or_true]
  rw [h1, hawait, hdup, hfrag, mem_checkAwait_iff syn st o c d hw,
    mem_checkAttributeDuplicates_iff syn st o c d, mem_checkOptionsElement_iff x d hw, hc]
  constructor
  · rintro (⟨ho, e, he, i, hi, ⟨ex, hp, ht, rfl⟩ | ⟨sp, ha, rfl⟩⟩ | ⟨e, he, h⟩ |
      (⟨e, he, i, hi, rfl⟩ | ⟨sp, h, rfl⟩) | ⟨e, he, dr, hd, ⟨hn, rfl⟩ | ⟨hv, rfl⟩⟩)
    · exact .await ho he hi hp ht
    · exact .arrow ho he hi ha
    · exact .item he h
    · exact .duplicate he hi
    · exact .static h
    · exact .optionName he hd hn
    · exact .optionValue he hd hv
  · intro h
    cases h with
    | item he h => exact .inr (.inl ⟨_, he, h⟩)
    | await ho he hi hp ht => exact .inl ⟨ho, _, he, _, hi, .inl ⟨_, hp, ht, rfl⟩⟩
    | arrow ho he hi ha => exact .inl ⟨ho, _, he, _, hi, .inr ⟨_, ha, rfl⟩⟩
    | duplicate he hi => exact .inr (.inr (.inl (.inl ⟨_, he, _, hi, rfl⟩)))
    | static h => exact .inr (.inr (.inl (.inr ⟨_, h, rfl⟩)))
    | optionName he hd hn => exact .inr (.inr (.inr ⟨_, he, _, hd, .inl ⟨hn, rfl⟩⟩))
    | optionValue he hd hv => exact .inr (.inr (.inr ⟨_, he, _, hd, .inr ⟨hv, rfl⟩⟩))

/-- **The five codes, both directions and for the whole of `check`** (sec-element-directives):
    for every component, all options and all answers of the oracles, `check` reports one of them
    exactly when `Rejected` gives it. (The errors for the name of a class expression that starts
    with `$` are errors of the same rules, so they add nothing.) -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔ Rejected syn st o c d := by
  have hs := severity_of_watched hw
  have h1 : d ∈ check syn st o c ↔
      d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
    simp [check, suppressed_error _ d hs]
  have hb : d ∈ (mkCtx syn st o c).base ↔ Rejected syn st o c d :=
    mem_base_iff syn st o c _ _ d hw
  rw [h1, hb]
  refine ⟨fun h => h.elim id fun h => ?_, .inl⟩
  unfold Ctx.checkClassNames at h
  obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
  unfold Ctx.classNameDiags at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; cases hw
  · exact (mem_base_iff syn st o c _ _ d hw).mp (List.mem_filter.mp h).1

end SvelteStatic.Pkg14ElementDirectives01
