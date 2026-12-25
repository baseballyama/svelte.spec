/-
  Annex D.3 (SvelteStatic): metatheory of the rules added for Annex B (legacy mode), the names of
  class expressions, duplicates in function bodies and in start tags, `for await`, the function
  bindings with `await`, the identifier names, and the `svelte-ignore` comments of the scripts
  (sec-annex-d-static-theorems). Every theorem is listed in SvelteStatic/Axioms.lean.
-/
import SvelteStatic.Theorems
import SvelteStatic.Graph

namespace SvelteStatic

open SvelteCore

/-! ## From the groups of rules to `check` -/

/-- An error of the groups of rules is a diagnostic of `check` (sec-diagnostic-codes). -/
theorem mem_check_of_base {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {d : Diagnostic} (h : d ∈ (mkCtx syn st o c).base) (he : d.severity = .error) :
    d ∈ check syn st o c := by
  simp [check, h, suppressed_error _ d he]

/-- An error for the name of a class expression is a diagnostic of `check`. -/
theorem mem_check_of_checkClassNames {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {d : Diagnostic} (h : d ∈ (mkCtx syn st o c).checkClassNames)
    (he : d.severity = .error) : d ∈ check syn st o c := by
  simp [check, h, suppressed_error _ d he]

/-- **`svelte-ignore` comments of the scripts never remove an error** (markup.ignore.script,
    sec-scriptignorecomment: a comment suppresses warnings): the errors of `check` are the errors
    of the rules, whatever comments the scripts contain. -/
theorem errors_check (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    errors (check syn st o c) =
      errors ((mkCtx syn st o c).base ++ (mkCtx syn st o c).checkClassNames) := by
  unfold check errors
  rw [List.filter_filter]
  apply List.filter_congr
  intro d _
  by_cases h : d.severity = .error
  · simp [h, suppressed_error _ d h]
  · simp [h]

/-! ## Later duplicates (scope.duplicate, attr.duplicate) -/

/-- **The later duplicates are exactly the elements preceded by a related element**: `d` is
    reported by `laterDups R seen l` exactly when `l = l₁ ++ d :: l₂` and an element of `seen`
    or of `l₁` is related to `d`. -/
theorem mem_laterDups {α : Type} (R : α → α → Bool) :
    ∀ (seen l : List α) (d : α),
      d ∈ Ctx.laterDups R seen l ↔ ∃ l₁ l₂, l = l₁ ++ d :: l₂ ∧ ∃ a ∈ seen ++ l₁, R a d = true
  | seen, [], d => by
    simp only [Ctx.laterDups, List.not_mem_nil, false_iff, not_exists, not_and]
    intro l₁ l₂ h
    exact absurd h.symm (by simp)
  | seen, b :: bs, d => by
    rw [Ctx.laterDups, List.mem_append, mem_laterDups R (seen ++ [b]) bs d]
    constructor
    · rintro (h | ⟨l₁, l₂, rfl, a, ha, hr⟩)
      · split at h
        · rename_i hany
          simp only [List.mem_singleton] at h
          subst h
          obtain ⟨a, ha, hr⟩ := List.any_eq_true.mp hany
          exact ⟨[], bs, rfl, a, by simpa using ha, hr⟩
        · simp at h
      · exact ⟨b :: l₁, l₂, rfl, a, by simpa [List.append_assoc] using ha, hr⟩
    · rintro ⟨l₁, l₂, he, a, ha, hr⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        left
        have : seen.any (fun x => R x b) = true := List.any_eq_true.mpr ⟨a, by simpa using ha, hr⟩
        simp only [this, ↓reduceIte, List.mem_singleton]
      | cons b' l₁ =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        right
        exact ⟨l₁, l₂, rfl, a, by simpa [List.append_assoc] using ha, hr⟩

/-- scope.duplicate in function bodies, end to end: when a fragment (other than a pattern)
    declares, inside a function body, two bindings with the same name in the same scope
    (`JsStatic.declScope`), neither by `var`, `check` rejects the later one with
    `declaration_duplicate` (also two function declarations, which ECMA-262 allows there). -/
theorem check_function_duplicate (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (f : FragOcc) (hf : f ∈ fragOccs st c) (_hr : (f.role == .pattern) = false)
    {l₁ l₂ : List JsBinding} {a b : JsBinding}
    (hl : (syn.declarations f.js).filter (fun b => b.depth > 0 && b.form != .var_) = l₁ ++ b :: l₂)
    (ha : a ∈ l₁) (hn : a.name = b.name) (hs : st.declScope a.span = st.declScope b.span) :
    diag .declaration_duplicate b.span ∈ check syn st o c := by
  refine mem_check_of_base ?_ rfl
  have hb : b ∈ Ctx.scopeDuplicates st.declScope
      ((syn.declarations f.js).filter (fun b => b.depth > 0 && b.form != .var_)) := by
    unfold Ctx.scopeDuplicates
    rw [mem_laterDups]
    exact ⟨l₁, l₂, hl, a, by simpa using ha, by simp [hn, hs]⟩
  have hd : diag .declaration_duplicate b.span ∈ (mkCtx syn st o c).checkDuplicates := by
    unfold Ctx.checkDuplicates
    simp only [List.mem_append]
    right
    simp only [List.mem_flatMap]
    refine ⟨f, by simpa [mkCtx] using hf, ?_⟩
    simp only [mkCtx]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  simp [Ctx.base, hd]

/-- attr.duplicate, bind.early.duplicate, style.duplicate and component.attr.duplicate, end to
    end: when two compared items of a start tag of the template have the same class and name
    (`attrKey`), `check` rejects the later one with `attribute_duplicate`. -/
theorem check_attribute_duplicate (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (v : FragVisit) (hv : v ∈ fragVisits st c) (e : Element)
    (he : Node.element e ∈ v.nodes) {l₁ l₂ : List (Nat × String × Span)} {k : Nat} {n : String}
    {sp sp' : Span} (hl : e.attributes.filterMap Ctx.attrKey = l₁ ++ (k, n, sp) :: l₂)
    (h1 : (k, n, sp') ∈ l₁) :
    diag .attribute_duplicate sp ∈ check syn st o c := by
  refine mem_check_of_base ?_ rfl
  have hsp : sp ∈ Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) := by
    unfold Ctx.laterDuplicates
    refine List.mem_map.mpr ⟨(k, n, sp), ?_, rfl⟩
    rw [mem_laterDups, hl]
    exact ⟨l₁, l₂, rfl, (k, n, sp'), by simpa using h1, by simp⟩
  have hd : diag .attribute_duplicate sp ∈ (mkCtx syn st o c).checkAttributeDuplicates := by
    unfold Ctx.checkAttributeDuplicates
    refine List.mem_append_left _ (List.mem_map.mpr ⟨sp, ?_, rfl⟩)
    refine List.mem_flatMap.mpr ⟨e, ?_, hsp⟩
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, by simpa [mkCtx] using hv, ?_⟩)
    exact List.mem_filterMap.mpr ⟨.element e, he, rfl⟩
  simp [Ctx.base, hd]

/-! ## Names of class expressions (scope.dollar.class-expression) -/

/-- `classNameDiags` reports at least one error at the name. -/
theorem mem_classNameDiags (ds : List Diagnostic) (r : RefOcc) :
    ∃ d ∈ Ctx.classNameDiags ds r, d.span = r.ref.span ∧ d.severity = .error := by
  unfold Ctx.classNameDiags
  cases hes : ds.filter (fun d => d.severity == .error && decide (d.span = r.ref.span)) with
  | nil => exact ⟨diag .dollar_prefix_invalid r.ref.span, by simp, rfl, rfl⟩
  | cons d rest =>
    have hd : d ∈ ds.filter (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
      rw [hes]; exact List.mem_cons_self
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    exact ⟨d, by simp, hd.2.2, hd.2.1⟩

/-- Every name of a class expression of `classRefOccs` is checked: `checkClassNames` reports an
    error at its span. -/
theorem checkClassNames_classRef (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (r : RefOcc) (hr : r ∈ classRefOccs syn st c) :
    ∃ d ∈ check syn st o c, d.span = r.ref.span ∧ d.severity = .error := by
  have hr' : r ∈ (mkCtx syn st o c).classRefs := by simpa [mkCtx] using hr
  suffices ∃ d ∈ (mkCtx syn st o c).checkClassNames, d.span = r.ref.span ∧ d.severity = .error by
    obtain ⟨d, hd, hs, he⟩ := this
    exact ⟨d, mem_check_of_checkClassNames hd he, hs, he⟩
  unfold Ctx.checkClassNames
  simp only [List.mem_flatMap]
  obtain ⟨d, hd, hs, he⟩ := mem_classNameDiags ((mkCtx syn st o c).withRef r).base r
  exact ⟨d, ⟨r, hr', hd⟩, hs, he⟩

/-- **scope.dollar.class-expression, by construction**: for every JavaScript fragment of the
    component, `check` rejects every class expression of it whose name starts with `$` and does
    not resolve to a binding declared inside the fragment (`JsStatic.classNames`) nor to a binding
    of the scopes of the component (for the module script, with the module-visible snippets): it
    reports an error at the name. Whether the name starts with `$` is decided by the model, not by
    the oracle; that the code is the one the rules give to a reference there is by construction
    (`checkClassNames`). -/
theorem check_classRef (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (f : FragOcc) (hf : f ∈ fragOccs st c) (i : Ident) (hi : i ∈ st.classNames f.js)
    (hd : i.name.startsWith "$" = true)
    (hb : resolve (if f.place == .moduleScript then f.env ++ [moduleSnippetFrame syn st c]
      else f.env) i.name = none) :
    ∃ d ∈ check syn st o c, d.span = i.span ∧ d.severity = .error := by
  let f' := if f.place == .moduleScript then
    { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f
  have hj : f'.js = f.js := by
    simp only [f']; split <;> rfl
  have he : f'.env = if f.place == .moduleScript then f.env ++ [moduleSnippetFrame syn st c]
      else f.env := by
    simp only [f']; split <;> rfl
  have hr : (⟨⟨i.name, i.span, .read, 0, false⟩, f'⟩ : RefOcc) ∈ classRefOccs syn st c := by
    unfold classRefOccs
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    refine List.mem_map.mpr ⟨i, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨by rw [hj]; exact hi, by
      rw [Bool.and_eq_true]; exact ⟨hd, by rw [Option.isNone_iff_eq_none]; exact he ▸ hb⟩⟩
  exact checkClassNames_classRef syn st o c _ hr

/-! ## Reactive statements (sec-orderreactivestatements, legacy.reactive.cycle) -/

/-- An edge of the graph of the reactive statements comes from a reactive statement. -/
theorem reactiveStatements_of_edge (x : Ctx) {a b : String} (h : (a, b) ∈ x.reactiveEdges) :
    x.reactiveStatements ≠ [] := by
  intro hn
  simp [Ctx.reactiveEdges, hn] at h

/-- The edges of the graph of the reactive statements are those of OrderReactiveStatements step 2
    (sec-orderreactivestatements): a pair `(a, d)` is an edge exactly when some reactive statement
    has `a` among its assignments and `d` among its dependencies, and `d` is not one of its
    assignments. The assignments and dependencies are those of `Ctx.assignments` and
    `Ctx.dependencies`, over the answers of the oracles. -/
theorem mem_reactiveEdges (x : Ctx) (a d : String) :
    (a, d) ∈ x.reactiveEdges ↔ ∃ code ∈ x.reactiveStatements,
      a ∈ x.assignments code ∧ d ∈ x.dependencies code ∧ d ∉ x.assignments code := by
  simp only [Ctx.reactiveEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    Prod.mk.injEq, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
  constructor
  · rintro ⟨code, hc, a', ha, d', ⟨hd, hn⟩, rfl, rfl⟩
    exact ⟨code, hc, ha, hd, fun h => hn _ h rfl⟩
  · rintro ⟨code, hc, ha, hd, hn⟩
    exact ⟨code, hc, a, ha, d, ⟨hd, fun y hy he => hn (he ▸ hy)⟩, rfl, rfl⟩

/-- legacy.reactive.cycle: in legacy mode, `checkLegacy` reports `reactive_declaration_cycle`
    exactly when the graph of the reactive statements (`reactiveEdges`) contains a cycle, a
    non-empty path from a binding to itself (`Graph.hasCycle_iff`). -/
theorem checkLegacy_cycle_iff (x : Ctx) (hl : x.runes = false) :
    (∃ d ∈ x.checkLegacy, d.code = .reactive_declaration_cycle) ↔
      ∃ a, Relation.TransGen (Graph.Edge x.reactiveEdges) a a := by
  rw [← Graph.hasCycle_iff]
  constructor
  · rintro ⟨d, hd, hc⟩
    unfold Ctx.checkLegacy at hd
    simp only [hl, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hd
    apply Classical.byContradiction
    intro hn
    simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false] at hd
    rcases hd with ((((hd | hd) | hd) | hd))
    · split at hd
      · simp only [List.mem_map] at hd
        obtain ⟨_, _, rfl⟩ := hd
        cases hc
      · cases hd
    · simp only [List.mem_map] at hd
      obtain ⟨_, _, rfl⟩ := hd
      cases hc
    · simp only [List.mem_flatMap, List.mem_filterMap] at hd
      obtain ⟨_, _, r, _, hr⟩ := hd
      split at hr
      · split at hr
        · cases hr; cases hc
        · cases hr
      · cases hr
    · simp only [List.mem_filterMap] at hd
      obtain ⟨_, _, hr⟩ := hd
      split at hr
      · cases hr
      · cases hr; cases hc
  · intro h
    obtain ⟨a, ha⟩ := (Graph.hasCycle_iff _).mp h
    have hedge : ∃ p, p ∈ x.reactiveEdges := by
      cases ha with
      | single h => exact ⟨_, h⟩
      | tail _ h => exact ⟨_, h⟩
    obtain ⟨⟨p1, p2⟩, hp⟩ := hedge
    have hne := reactiveStatements_of_edge x hp
    obtain ⟨s, rest, hs⟩ : ∃ s rest, x.reactiveStatements = s :: rest := by
      cases hrs : x.reactiveStatements with
      | nil => exact absurd hrs hne
      | cons s rest => exact ⟨s, rest, rfl⟩
    refine ⟨diag .reactive_declaration_cycle s.span, ?_, rfl⟩
    unfold Ctx.checkLegacy
    simp [hl, h, hs]

/-- **legacy.reactive.cycle, end to end**: in legacy mode, `check` rejects a component whose
    reactive statements depend on each other in a cycle with `reactive_declaration_cycle`. -/
theorem check_reactive_cycle (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hm : determineMode syn st o c = .legacy)
    (h : ∃ a, Relation.TransGen (Graph.Edge (mkCtx syn st o c).reactiveEdges) a a) :
    ∃ d ∈ check syn st o c, d.code = .reactive_declaration_cycle := by
  have hl : (mkCtx syn st o c).runes = false := by simp [Ctx.runes, mkCtx, hm]
  obtain ⟨d, hd, hc⟩ := (checkLegacy_cycle_iff _ hl).mpr h
  refine ⟨d, mem_check_of_base ?_ (by rw [Diagnostic.severity, hc]; rfl), hc⟩
  simp [Ctx.base, hd]

/-! ## `for await`, `await` in function bindings, identifier names -/

/-- **source.tla.for-await, by construction** (the hypotheses are the condition of
    `checkAwait`): without `experimental.async`, `check` rejects an item
    of the instance script that contains a `for await` statement outside functions
    (`JsStatic.forAwait`) with `experimental_async`, as it rejects a top-level `await`
    expression (async.enable.required-tla). -/
theorem check_forAwait (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (ho : o.experimentalAsync = false) (it : TopLevelItem)
    (hit : it ∈ (mkCtx syn st o c).instItems) (hf : st.forAwait (fragOccs.itemCode it) = true) :
    diag .experimental_async (fragOccs.itemCode it).span ∈ check syn st o c := by
  refine mem_check_of_base ?_ rfl
  have hd : diag .experimental_async (fragOccs.itemCode it).span ∈
      (mkCtx syn st o c).checkAwait := by
    unfold Ctx.checkAwait
    simp only [mkCtx] at hit ⊢
    simp only [ho, Bool.not_false, ↓reduceIte, List.map_append, List.mem_append, List.mem_map,
      List.mem_filterMap]
    left; left
    exact ⟨_, ⟨it, hit, by simp [hf]⟩, rfl⟩
  simp [Ctx.base, hd]

/-- **bind.early.await and async.enable.illegal-directive, by construction** (the hypotheses
    are the condition of `checkAwait`): `check` rejects a
    function binding (`bind:x={get, set}`) one of whose operands is an arrow function with an
    `await` directly in its body (`JsStatic.arrowBodyAwait`), with `illegal_await_expression`
    when `experimental.async` is set and `experimental_async` otherwise. -/
theorem check_bind_arrow_await (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (b : Ctx.BindOcc) (hb : b ∈ (mkCtx syn st o c).binds) {e : Js}
    (he : b.d.value.bind (·.singleExpression?) = some e) {ops : List Js}
    (hs : syn.shape (eraseTs syn e) = .sequence ops) {op : Js} (hop : op ∈ ops)
    (ha : st.arrowBodyAwait ((mkCtx syn st o c).arrowOperand op) = true) :
    diag (if o.experimentalAsync then .illegal_await_expression else .experimental_async) e.span ∈
      check syn st o c := by
  refine mem_check_of_base ?_ (by split <;> rfl)
  have hm : e.span ∈ (mkCtx syn st o c).binds.filterMap (fun b =>
      (b.d.value.bind (·.singleExpression?)).bind (fun e =>
        match syn.shape (eraseTs syn e) with
        | .sequence ops =>
          if ops.any (fun o' => st.arrowBodyAwait ((mkCtx syn st o c).arrowOperand o')) then
            some e.span else none
        | _ => none)) := by
    refine List.mem_filterMap.mpr ⟨b, hb, ?_⟩
    rw [he]
    simp only [Option.bind_some, hs]
    have : ops.any (fun o' => st.arrowBodyAwait ((mkCtx syn st o c).arrowOperand o')) = true :=
      List.any_eq_true.mpr ⟨op, hop, ha⟩
    simp [this]
  have hd : diag (if o.experimentalAsync then .illegal_await_expression else .experimental_async)
      e.span ∈ (mkCtx syn st o c).checkAwait := by
    unfold Ctx.checkAwait
    cases hx : o.experimentalAsync
    · simp only [mkCtx] at hm ⊢
      simp only [hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.mem_map,
        List.mem_append]
      exact ⟨e.span, Or.inr hm, rfl⟩
    · simp only [mkCtx] at hm ⊢
      simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        List.mem_map]
      exact Or.inr ⟨e.span, hm, rfl⟩
  simp [Ctx.base, hd]

/-- **async.enable.runes-only for function bindings** (sec-issuspendingawait step 2): with
    `experimental.async`, a component in legacy mode with an `await` directly in the body of an
    arrow-function getter or setter of a function binding is rejected with
    `legacy_await_invalid`. -/
theorem check_bind_arrow_legacy (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (ha : o.experimentalAsync = true) (hm : (mkCtx syn st o c).mode = .legacy)
    (b : Ctx.BindOcc) (hb : b ∈ (mkCtx syn st o c).binds) {e : Js}
    (he : b.d.value.bind (·.singleExpression?) = some e) {ops : List Js}
    (hs : syn.shape (eraseTs syn e) = .sequence ops) {op : Js} (hop : op ∈ ops)
    (haw : st.arrowBodyAwait ((mkCtx syn st o c).arrowOperand op) = true) :
    ∃ sp, diag .legacy_await_invalid sp ∈ check syn st o c := by
  have hmem : e.span ∈ (mkCtx syn st o c).binds.filterMap (fun b =>
      (b.d.value.bind (·.singleExpression?)).bind (fun e =>
        match (mkCtx syn st o c).syn.shape (eraseTs (mkCtx syn st o c).syn e) with
        | .sequence ops =>
          if ops.any (fun o' => (mkCtx syn st o c).st.arrowBodyAwait
              ((mkCtx syn st o c).arrowOperand o')) then some e.span else none
        | _ => none)) := by
    refine List.mem_filterMap.mpr ⟨b, hb, ?_⟩
    rw [he]
    have h1 : (mkCtx syn st o c).syn.shape (eraseTs (mkCtx syn st o c).syn e) = .sequence ops := hs
    simp only [Option.bind_some, h1]
    exact ite_eq_left (List.any_eq_true.mpr ⟨op, hop, haw⟩)
  have head : ∀ l : List Span, e.span ∈ l → ∃ sp, sp ∈ l.take 1 := by
    intro l hl
    cases l with
    | nil => cases hl
    | cons a l => exact ⟨a, by simp⟩
  have hx : (mkCtx syn st o c).opts.experimentalAsync = true := ha
  have hd : ∃ sp, diag .legacy_await_invalid sp ∈ (mkCtx syn st o c).checkAwait := by
    unfold Ctx.checkAwait
    simp only [hx, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    obtain ⟨sp, hsp⟩ := head _ (List.mem_append_right _ hmem)
    exact ⟨sp, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨sp, hsp, rfl⟩))⟩
  obtain ⟨sp, hsp⟩ := hd
  exact ⟨sp, mem_check_of_base (by simp [Ctx.base, hsp]) rfl⟩

/-- The model decides ASCII itself: on a name of ASCII characters, `isIdentifierName` does not
    depend on the Unicode answers of the oracle (`JsStatic.idStart`, `JsStatic.idContinue`,
    sec-external-unicode). -/
theorem isIdentifierName_ascii (st st' : JsStatic) (s : String)
    (h : ∀ ch ∈ s.toList, ch.toNat < 128) :
    isIdentifierName st s = isIdentifierName st' s := by
  unfold isIdentifierName
  cases hs : s.toList with
  | nil => rfl
  | cons ch cs =>
    rw [hs] at h
    have hc := h ch List.mem_cons_self
    have e1 : isIdStart st ch = isIdStart st' ch := by simp [isIdStart, hc]
    have e2 : ∀ l : List Char, (∀ y ∈ l, y.toNat < 128) → l.all (isIdPart st) = l.all (isIdPart st') := by
      intro l hl
      induction l with
      | nil => rfl
      | cons y ys ih =>
        have hy := hl y List.mem_cons_self
        simp only [List.all_cons]
        rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
        simp [isIdPart, hy]
    simp only
    rw [e1, e2 cs (fun z hz => h z (List.mem_cons_of_mem _ hz))]

end SvelteStatic
