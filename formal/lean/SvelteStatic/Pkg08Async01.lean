/-
  Annex D.5 (SvelteStatic), package 08-async-01: the static rules for `await`
  (sec-async-enabling-early-errors) with IsSuspendingAwait decided on the ECMAScript syntax trees.

  `checkAsync` is the unified check of a component (`checkUnifiedFull`) in which the diagnostics
  with the codes `experimental_async`, `legacy_await_invalid` and `illegal_await_expression` are
  replaced by those of `awaitDiags`, which reads the trees (Pkg08Async01Tree.lean) instead of the
  answers of ContainsTopLevelAwait. `checkAsyncModule` does the same for a Svelte module.
  `svelte-model pkg-08-async-01` runs both.

  The theorems state each requirement for every component, options object and oracle: a code is
  reported exactly when the component has a suspending `await` of the kind that the requirement
  names. They are about codes by name, so a diagnostic of any other rule with the same name would
  break them.
-/
import SvelteStatic.Pkg08Async01Tree

namespace SvelteStatic.Pkg08Async01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## Template expressions and their positions -/

/-- What the static rules do with a suspending `await` in a template expression in async mode:
    accept it (async.suspending.positions), or reject it in the expression of a `use:`,
    `transition:`, `in:`, `out:` or `animate:` directive or an attachment (`banned`), or in the
    expression of a `bind:` directive (`binding`), async.enable.illegal-directive. -/
inductive PosKind where
  | allowed | banned | binding
deriving Repr, DecidableEq, Inhabited

/-- The kind of a fragment of the template, from its role; `none` for a pattern or a parameter
    list, which is not a template expression (sec-issuspendingawait step 2.a). -/
def posKind : Role → Option PosKind
  | .statement | .pattern => none
  | .constInit | .declaration | .expression => some .allowed
  | .attach => some .banned
  | .directive k _ => match k with
    | .use | .transition | .in_ | .out | .animate => some .banned
    | .bind => some .binding
    | .on | .class_ | .style => some .allowed
    | .let_ => none

/-- The template expressions of a node (sec-issuspendingawait step 2.a), with their kinds. The
    constructors with the kind `allowed` other than `eachKey`, `declaration`, `debug` and `onValue`
    are the positions of async.suspending.positions: an attribute value covers the attributes of
    elements, of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:boundary`, the props
    of a component and the `this` attribute of `svelte:element`; an expression tag of a `title` in
    `svelte:head` is an expression tag of a nested fragment. The key of an each block and the
    declaration of a declaration tag (decl.await.option) are template expressions that
    async.suspending.positions does not list. -/
inductive Position : Node → Js → PosKind → Prop
  | expressionTag (t : ExpressionTag) : Position (.expressionTag t) t.expr .allowed
  | attribute {e : Element} {a : Attribute} {js : Js} :
      AttrItem.attribute a ∈ e.attributes → js ∈ valueExprs a.value → Position (.element e) js .allowed
  | spread {e : Element} {js : Js} {sp : Span} :
      AttrItem.spread js sp ∈ e.attributes → Position (.element e) js .allowed
  | classOrStyle {e : Element} {d : Directive} {v : AttrValue} {js : Js} :
      AttrItem.directive d ∈ e.attributes → d.kind = .class_ ∨ d.kind = .style → d.value = some v →
      js ∈ valueExprs v → Position (.element e) js .allowed
  | onValue {e : Element} {d : Directive} {v : AttrValue} {js : Js} :
      AttrItem.directive d ∈ e.attributes → d.kind = .on → d.value = some v →
      js ∈ valueExprs v → Position (.element e) js .allowed
  | ifTest {b : IfBlock} {br : IfBranch} : br ∈ b.branches → Position (.ifBlock b) br.test .allowed
  | eachCollection (b : EachBlock) : Position (.eachBlock b) b.expression .allowed
  | eachKey {b : EachBlock} {k : Js} : b.key = some k → Position (.eachBlock b) k .allowed
  | keyExpression (b : KeyBlock) : Position (.keyBlock b) b.expression .allowed
  | awaitExpression (b : AwaitBlock) : Position (.awaitBlock b) b.expression .allowed
  | html (t : HtmlTag) : Position (.htmlTag t) t.expr .allowed
  | render (t : RenderTag) : Position (.renderTag t) t.expr .allowed
  | constInit (t : ConstTag) : Position (.constTag t) t.init .allowed
  | declaration (t : DeclarationTag) : Position (.declarationTag t) t.declaration .allowed
  | debug {t : DebugTag} {js : Js} : t.expr = some js → Position (.debugTag t) js .allowed
  | bannedDirective {e : Element} {d : Directive} {v : AttrValue} {js : Js} :
      AttrItem.directive d ∈ e.attributes →
      d.kind = .use ∨ d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨ d.kind = .animate →
      d.value = some v → js ∈ valueExprs v → Position (.element e) js .banned
  | attach {e : Element} {js : Js} {sp : Span} :
      AttrItem.attach js sp ∈ e.attributes → Position (.element e) js .banned
  | bind {e : Element} {d : Directive} {v : AttrValue} {js : Js} :
      AttrItem.directive d ∈ e.attributes → d.kind = .bind → d.value = some v →
      js ∈ valueExprs v → Position (.element e) js .binding

theorem attrFrags_position (env : Env) (anc : List Anc) (e : Element) (js : Js) (k : PosKind) :
    (∃ i ∈ e.attributes, ∃ f ∈ attrFrags env anc i, f.js = js ∧ f.place = .template ∧
      posKind f.role = some k) ↔ Position (.element e) js k := by
  constructor
  · rintro ⟨i, hi, f, hf, rfl, -, hk⟩
    cases i with
    | «attribute» a =>
      simp only [attrFrags, List.mem_map] at hf
      obtain ⟨j, hj, rfl⟩ := hf
      cases hk; exact .attribute hi hj
    | spread j sp =>
      simp only [attrFrags, List.mem_singleton] at hf
      subst hf; cases hk; exact .spread hi
    | attach j sp =>
      simp only [attrFrags, List.mem_singleton] at hf
      subst hf; cases hk; exact .attach hi
    | directive d =>
      simp only [attrFrags] at hf
      split at hf
      · cases hf
      · rw [List.mem_map] at hf
        obtain ⟨j, hj, rfl⟩ := hf
        cases hv : d.value with
        | none => rw [hv] at hj; cases hj
        | some v =>
          rw [hv] at hj
          cases hd : d.kind <;> simp only [posKind, hd, Option.some.injEq, reduceCtorEq] at hk <;>
            subst hk
          · exact .bind hi hd hv hj
          · exact .onValue hi hd hv hj
          · exact .classOrStyle hi (.inl hd) hv hj
          · exact .classOrStyle hi (.inr hd) hv hj
          all_goals exact .bannedDirective hi (by simp [hd]) hv hj
  · intro h
    have dir : ∀ {d : Directive} {v : AttrValue}, AttrItem.directive d ∈ e.attributes →
        d.kind ≠ .let_ → d.value = some v → js ∈ valueExprs v →
        posKind (.directive d.kind d.name) = some k →
        ∃ i ∈ e.attributes, ∃ f ∈ attrFrags env anc i, f.js = js ∧ f.place = .template ∧
          posKind f.role = some k := by
      intro d v hi hl hv hj hk
      refine ⟨_, hi, ⟨js, env, .template, .directive d.kind d.name, anc⟩, ?_, rfl, rfl, hk⟩
      have hl' : (d.kind == DirectiveKind.let_) = false := by
        cases hd : d.kind <;> first | rfl | exact absurd hd hl
      simp only [attrFrags, hl', Bool.false_eq_true, ↓reduceIte, hv, Option.elim]
      exact List.mem_map.mpr ⟨js, hj, rfl⟩
    cases h with
    | «attribute» hi hj =>
      exact ⟨_, hi, ⟨js, env, .template, .expression, anc⟩, List.mem_map.mpr ⟨js, hj, rfl⟩, rfl, rfl, rfl⟩
    | spread hi => exact ⟨_, hi, _, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
    | attach hi => exact ⟨_, hi, _, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
    | classOrStyle hi hd hv hj =>
      rcases hd with hd | hd <;> exact dir hi (by simp [hd]) hv hj (by simp [posKind, hd])
    | onValue hi hd hv hj => exact dir hi (by simp [hd]) hv hj (by simp [posKind, hd])
    | bind hi hd hv hj => exact dir hi (by simp [hd]) hv hj (by simp [posKind, hd])
    | bannedDirective hi hd hv hj =>
      rcases hd with hd | hd | hd | hd | hd <;>
        exact dir hi (by simp [hd]) hv hj (by simp [posKind, hd])

theorem nodeFrags_position (st : JsStatic) (env : Env) (anc : List Anc) (n : Node) (js : Js)
    (k : PosKind) :
    (∃ f ∈ nodeFrags st env anc n, f.js = js ∧ f.place = .template ∧ posKind f.role = some k) ↔
      Position n js k := by
  cases n with
  | element e =>
    rw [← attrFrags_position env anc]
    simp only [nodeFrags, List.mem_flatMap]
    constructor
    · rintro ⟨f, ⟨i, hi, hf⟩, h⟩; exact ⟨i, hi, f, hf, h⟩
    · rintro ⟨i, hi, f, hf, h⟩; exact ⟨f, ⟨i, hi, hf⟩, h⟩
  | text t => exact ⟨fun ⟨_, hf, _⟩ => (by cases hf), fun h => (by cases h)⟩
  | comment t => exact ⟨fun ⟨_, hf, _⟩ => (by cases hf), fun h => (by cases h)⟩
  | expressionTag t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; cases hk; constructor
    · intro h; cases h; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  | keyBlock t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; cases hk; constructor
    · intro h; cases h; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  | htmlTag t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; cases hk; constructor
    · intro h; cases h; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  | renderTag t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; cases hk; constructor
    · intro h; cases h; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  | declarationTag t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; cases hk; constructor
    · intro h; cases h; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  | constTag t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · cases hk
      · cases hk; constructor
    · intro h; cases h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl, rfl, rfl⟩
  | snippetBlock b =>
    constructor
    · rintro ⟨f, hf, -, -, hk⟩
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; cases hk
    · intro h; cases h
  | debugTag t =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_map, Option.mem_toList] at hf
      obtain ⟨j, hj, rfl⟩ := hf; cases hk; exact .debug hj
    · intro h; cases h with
      | debug hj => exact ⟨_, List.mem_map.mpr ⟨js, by simp [hj], rfl⟩, rfl, rfl, rfl⟩
  | ifBlock b =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_map] at hf
      obtain ⟨br, hbr, rfl⟩ := hf; cases hk; exact .ifTest hbr
    · intro h; cases h with
      | ifTest hbr => exact ⟨_, List.mem_map.mpr ⟨_, hbr, rfl⟩, rfl, rfl, rfl⟩
  | eachBlock b =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_append, List.mem_singleton, List.mem_map, Option.mem_toList] at hf
      rcases hf with (rfl | ⟨p, hp, rfl⟩) | ⟨j, hj, rfl⟩
      · cases hk; exact .eachCollection b
      · cases hk
      · cases hk; exact .eachKey hj
    · intro h; cases h with
      | eachCollection => exact ⟨⟨b.expression, env, .template, .expression, anc⟩, by simp [nodeFrags], rfl, rfl, rfl⟩
      | eachKey hj =>
        exact ⟨⟨js, eachFrame st b :: env, .template, .expression, anc⟩, by simp [nodeFrags, hj], rfl, rfl, rfl⟩
  | awaitBlock b =>
    constructor
    · rintro ⟨f, hf, rfl, -, hk⟩
      simp only [nodeFrags, List.mem_append, List.mem_singleton] at hf
      rcases hf with (rfl | hf) | hf
      · cases hk; constructor
      · cases ht : b.thenClause with
        | none => rw [ht] at hf; cases hf
        | some cl =>
          rw [ht] at hf; simp only [Option.elim, List.mem_map] at hf
          obtain ⟨p, _, rfl⟩ := hf; cases hk
      · cases ht : b.catchClause with
        | none => rw [ht] at hf; cases hf
        | some cl =>
          rw [ht] at hf; simp only [Option.elim, List.mem_map] at hf
          obtain ⟨p, _, rfl⟩ := hf; cases hk
    · intro h; cases h
      exact ⟨⟨b.expression, env, .template, .expression, anc⟩, by simp [nodeFrags], rfl, rfl, rfl⟩

/-- **The template expressions that the rules see are those of the template**
    (sec-issuspendingawait step 2.a, async.suspending.positions): a fragment of the component is a
    template expression of kind `k` exactly for the expressions at the positions of kind `k` of the
    nodes of the fragments of the template. -/
theorem frags_position (st : JsStatic) (c : Component) (js : Js) (k : PosKind) :
    (∃ f ∈ fragOccs st c, f.js = js ∧ f.place = .template ∧ posKind f.role = some k) ↔
      ∃ v ∈ fragVisits st c, ∃ n ∈ v.nodes, Position n js k := by
  constructor
  · rintro ⟨f, hf, h⟩
    simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
    rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨v, hv, n, hn, hf⟩
    · cases h.2.1
    · cases h.2.1
    · exact ⟨v, hv, n, hn, (nodeFrags_position st v.env v.ancestors n js k).mp ⟨f, hf, h⟩⟩
  · rintro ⟨v, hv, n, hn, h⟩
    obtain ⟨f, hf, h⟩ := (nodeFrags_position st v.env v.ancestors n js k).mpr h
    refine ⟨f, ?_, h⟩
    simp only [fragOccs, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨v, hv, n, hn, hf⟩

/-! ## The trees of a component -/

/-- The syntax trees of a component as the ECMAScript parser gives them (sec-annex-d-static-es): the
    statements of the instance script and of the module script, and the tree of each template
    expression. -/
structure Trees where
  inst : List Es
  mod : List Es
  tmpl : Js → List Es

/-- The trees in the groups of the input: the groups of the scripts, and for a template expression
    the group of the template that covers its span (sec-annex-d-static-es). -/
def treesOf (gs : List PlacedGroup) : Trees where
  inst := (gs.filter (fun g => g.place == .instanceScript)).flatMap (·.roots)
  mod := (gs.filter (fun g => g.place == .moduleScript)).flatMap (·.roots)
  tmpl js := ((gs.find? (fun g => g.place == .template && covers g.span js.span)).map (·.roots)).getD []

/-- A tree of the component with its root, and for a template expression its fragment and kind
    (sec-issuspendingawait). -/
structure Src where
  root : Root
  tree : Es
  frag : Option (FragOcc × PosKind) := none

/-- The template expressions of the component with their kinds (sec-issuspendingawait step 2.a). -/
def templateExprs (frags : List FragOcc) : List (FragOcc × PosKind) :=
  frags.filterMap (fun f =>
    if f.place == .template then (posKind f.role).map (fun k => (f, k)) else none)

theorem mem_templateExprs {frags : List FragOcc} {f : FragOcc} {k : PosKind} :
    (f, k) ∈ templateExprs frags ↔ f ∈ frags ∧ f.place = .template ∧ posKind f.role = some k := by
  unfold templateExprs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, h⟩
    split at h
    · rename_i hp
      cases hk : posKind g.role with
      | none => rw [hk] at h; cases h
      | some k' => rw [hk] at h; cases h; exact ⟨hg, by simpa using hp, hk⟩
    · cases h
  · rintro ⟨hf, hp, hk⟩
    exact ⟨f, hf, by simp [hp, hk]⟩

/-- Every tree of the component (sec-issuspendingawait). -/
def sources (T : Trees) (frags : List FragOcc) : List Src :=
  T.inst.map (fun e => { root := .instance, tree := e }) ++
  T.mod.map (fun e => { root := .module, tree := e }) ++
  (templateExprs frags).flatMap (fun fk => (T.tmpl fk.1.js).map (fun e =>
    { root := .template (fk.2 == .binding), tree := e, frag := some fk }))

/-! ## The await expressions -/

/-- The span of an `AwaitExpression` (sec-issuspendingawait). -/
def awaitSpan : Es → Option Span
  | .await _ sp => some sp
  | _ => none

/-- The span of a `for await` statement (sec-issuspendingawait, source.tla.for-await). -/
def forAwaitSpan : Es → Option Span
  | .forInOf true _ _ _ sp => some sp
  | _ => none

/-- `AwaitAt s p sp`: the tree `s` has an `AwaitExpression` with the span `sp` whose ancestors are
    `p`, nearest first (sec-issuspendingawait). -/
def AwaitAt (s : Src) (p : List Step) (sp : Span) : Prop := ∃ a, At s.tree p (.await a sp)

/-- `ForAwaitAt s p sp`: the tree `s` has a `for await` statement with the span `sp` whose ancestors
    are `p` (source.tla.for-await). -/
def ForAwaitAt (s : Src) (p : List Step) (sp : Span) : Prop :=
  ∃ l r b, At s.tree p (.forInOf true l r b sp)

/-- The `await` expressions of a tree with their ancestors. -/
def awaits (s : Src) : List (List Step × Span) :=
  (occsFrom [] s.tree).filterMap (fun o => (awaitSpan o.2).map (fun sp => (o.1, sp)))

/-- The `for await` statements of a tree with their ancestors. -/
def forAwaits (s : Src) : List (List Step × Span) :=
  (occsFrom [] s.tree).filterMap (fun o => (forAwaitSpan o.2).map (fun sp => (o.1, sp)))

theorem mem_awaits {s : Src} {p : List Step} {sp : Span} : (p, sp) ∈ awaits s ↔ AwaitAt s p sp := by
  unfold awaits AwaitAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, n⟩, hq, h⟩
    rw [mem_occs] at hq
    cases n <;> simp [awaitSpan] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, hq⟩
  · rintro ⟨a, h⟩; exact ⟨(p, .await a sp), mem_occs.mpr h, rfl⟩

theorem mem_forAwaits {s : Src} {p : List Step} {sp : Span} :
    (p, sp) ∈ forAwaits s ↔ ForAwaitAt s p sp := by
  unfold forAwaits ForAwaitAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, n⟩, hq, h⟩
    rw [mem_occs] at hq
    cases n <;> simp [forAwaitSpan] at h
    rename_i b _ _ _ _
    cases b
    · simp at h
    · simp only [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, _, hq⟩
  · rintro ⟨l, r, b, h⟩; exact ⟨(p, .forInOf true l r b sp), mem_occs.mpr h, rfl⟩

/-- The suspending `await` expressions, and the `for await` statements that count as such, of the
    trees of a component (sec-issuspendingawait). -/
def SuspendingAwait (R : Runes) (srcs : List Src) (sp : Span) : Prop :=
  (∃ s ∈ srcs, ∃ p, AwaitAt s p sp ∧ Suspending R s.root p) ∨
    ∃ s ∈ srcs, s.root = .instance ∧ ∃ p, ForAwaitAt s p sp ∧ TopLevel R p

/-- async.enable.required-tla: a suspending `await` of the instance script that is not inside a
    `$derived(...)` argument: a top-level `await`, or a top-level `for await` statement. -/
def TopLevelAwait (R : Runes) (srcs : List Src) (sp : Span) : Prop :=
  ∃ s ∈ srcs, s.root = .instance ∧ ∃ p, TopLevel R p ∧
    ((AwaitAt s p sp ∧ ∀ q ∈ p, ¬RuneArg R "$derived" q) ∨ ForAwaitAt s p sp)

/-- async.enable.required-derived: a suspending `await` in the argument of a `$derived(...)` call, in
    any part. -/
def DerivedAwait (R : Runes) (srcs : List Src) (sp : Span) : Prop :=
  ∃ s ∈ srcs, ∃ p, AwaitAt s p sp ∧ InDerivedArg R p

/-- async.enable.required-template: a suspending `await` of a template expression of a kind that
    `K` accepts (sec-issuspendingawait step 2.a), with its fragment. -/
def TemplateAwait (srcs : List Src) (K : PosKind → Prop) (f : FragOcc) (sp : Span) : Prop :=
  ∃ s ∈ srcs, ∃ b k, s.root = .template b ∧ s.frag = some (f, k) ∧ K k ∧
    ∃ p, AwaitAt s p sp ∧ InTemplateExpr b p

/-- The top-level awaits (async.enable.required-tla). -/
def topAwaits (R : Runes) (srcs : List Src) : List Span :=
  (srcs.filter (fun s => decide (s.root = .instance))).flatMap (fun s =>
    ((awaits s).filter (fun a => topLevelB R a.1 && a.1.all (fun q => !runeArg R "$derived" q))).map
      (·.2) ++
    ((forAwaits s).filter (fun a => topLevelB R a.1)).map (·.2))

/-- The awaits in arguments of `$derived(...)` (async.enable.required-derived). -/
def derivedAwaits (R : Runes) (srcs : List Src) : List Span :=
  srcs.flatMap (fun s => ((awaits s).filter (fun a => derivedB R a.1)).map (·.2))

/-- The suspending awaits of the template expressions, with the fragment and its kind
    (async.enable.required-template). -/
def templateAwaits (srcs : List Src) : List (FragOcc × PosKind × Span) :=
  srcs.flatMap (fun s => match s.root, s.frag with
    | .template b, some (f, k) => ((awaits s).filter (fun a => templateB b a.1)).map (fun a => (f, k, a.2))
    | _, _ => [])

/-- The `await` with the ancestors `p` in a template expression of kind `k` is the whole expression of a
    `bind:` directive: `bind:x={await e}` is not a valid binding target and is rejected with
    `bind_invalid_expression` instead (async.enable.illegal-directive, bind.early.expression). -/
def IsBindTarget (k : PosKind) (p : List Step) : Prop := k = .binding ∧ p = []

instance (k : PosKind) (p : List Step) : Decidable (IsBindTarget k p) :=
  decidable_of_iff (k = .binding ∧ p.isEmpty = true) (by simp [IsBindTarget])

/-- The spans of the template expressions that must not have a suspending `await` and have one
    (async.enable.illegal-directive): an `await` whose nearest root is the argument of a `$derived(...)`
    call is not one of them. -/
def illegalSpans (R : Runes) (srcs : List Src) : List Span :=
  srcs.filterMap (fun s => match s.root, s.frag with
    | .template b, some (f, k) =>
      if k ≠ .allowed ∧ (awaits s).any (fun a => templateB b a.1 &&
          (a.1.all (fun q => !runeArg R "$derived" q) && !decide (IsBindTarget k a.1))) = true then
        some f.js.span else none
    | _, _ => none)

theorem mem_illegalSpans (R : Runes) (srcs : List Src) (sp : Span) :
    sp ∈ illegalSpans R srcs ↔ ∃ s ∈ srcs, ∃ b f k, s.root = .template b ∧ s.frag = some (f, k) ∧
      k ≠ .allowed ∧ f.js.span = sp ∧ ∃ p asp, AwaitAt s p asp ∧ InTemplateExpr b p ∧
        (∀ q ∈ p, ¬RuneArg R "$derived" q) ∧ ¬IsBindTarget k p := by
  unfold illegalSpans
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    split at h
    · rename_i b f k hr hf
      split at h
      · rename_i hc
        cases h
        obtain ⟨⟨p, asp⟩, ha, h⟩ := List.any_eq_true.mp hc.2
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.all_eq_true] at h
        have h3 : ∀ q ∈ p, ¬RuneArg R "$derived" q := by
          intro q hq hr
          have := h.2.1 q hq
          rw [(runeArg_iff R _ q).mpr hr] at this
          cases this
        exact ⟨s, hs, b, f, k, hr, hf, hc.1, rfl, p, asp, mem_awaits.mp ha, (templateB_iff b p).mp h.1,
          h3, h.2.2⟩
      · cases h
    · cases h
  · rintro ⟨s, hs, b, f, k, hr, hf, hk, rfl, p, asp, ha, ht, hd, hb⟩
    refine ⟨s, hs, ?_⟩
    simp only [hr, hf]
    rw [ite_eq_left]
    refine ⟨hk, List.any_eq_true.mpr ⟨(p, asp), mem_awaits.mpr ha, ?_⟩⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true]
    refine ⟨(templateB_iff b p).mpr ht, fun q hq => ?_, hb⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, runeArg_iff]
    exact hd q hq

theorem mem_topAwaits (R : Runes) (srcs : List Src) (sp : Span) :
    sp ∈ topAwaits R srcs ↔ TopLevelAwait R srcs sp := by
  have hd : ∀ p : List Step, p.all (fun q => !runeArg R "$derived" q) = true ↔
      ∀ q ∈ p, ¬RuneArg R "$derived" q := by
    intro p; rw [List.all_eq_true]
    refine forall_congr' fun q => forall_congr' fun _ => ?_
    rw [Bool.not_eq_true', ← runeArg_iff]; simp
  unfold topAwaits TopLevelAwait
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map,
    Bool.and_eq_true]
  constructor
  · rintro ⟨s, ⟨hs, hr⟩, ⟨⟨p, sp'⟩, ⟨ha, h1, h2⟩, rfl⟩ | ⟨⟨p, sp'⟩, ⟨ha, h1⟩, rfl⟩⟩
    · exact ⟨s, hs, hr, p, (topLevelB_iff R p).mp h1, Or.inl ⟨mem_awaits.mp ha, (hd p).mp h2⟩⟩
    · exact ⟨s, hs, hr, p, (topLevelB_iff R p).mp h1, Or.inr (mem_forAwaits.mp ha)⟩
  · rintro ⟨s, hs, hr, p, h1, ⟨ha, h2⟩ | ha⟩
    · exact ⟨s, ⟨hs, hr⟩, Or.inl ⟨(p, sp),
        ⟨mem_awaits.mpr ha, (topLevelB_iff R p).mpr h1, (hd p).mpr h2⟩, rfl⟩⟩
    · exact ⟨s, ⟨hs, hr⟩, Or.inr ⟨(p, sp), ⟨mem_forAwaits.mpr ha, (topLevelB_iff R p).mpr h1⟩, rfl⟩⟩

theorem mem_derivedAwaits (R : Runes) (srcs : List Src) (sp : Span) :
    sp ∈ derivedAwaits R srcs ↔ DerivedAwait R srcs sp := by
  unfold derivedAwaits DerivedAwait
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨s, hs, ⟨p, sp'⟩, ⟨ha, h⟩, rfl⟩
    exact ⟨s, hs, p, mem_awaits.mp ha, (derivedB_iff R p).mp h⟩
  · rintro ⟨s, hs, p, ha, h⟩
    exact ⟨s, hs, (p, sp), ⟨mem_awaits.mpr ha, (derivedB_iff R p).mpr h⟩, rfl⟩

theorem mem_templateAwaits (srcs : List Src) (f : FragOcc) (k : PosKind) (sp : Span) :
    (f, k, sp) ∈ templateAwaits srcs ↔ TemplateAwait srcs (· = k) f sp := by
  unfold templateAwaits TemplateAwait
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, h⟩
    split at h
    · rename_i b f' k' hr hf
      simp only [List.mem_map, List.mem_filter] at h
      obtain ⟨⟨p, sp'⟩, ⟨ha, ht⟩, h⟩ := h
      cases h
      exact ⟨s, hs, b, k, hr, hf, rfl, p, mem_awaits.mp ha, (templateB_iff b p).mp ht⟩
    · cases h
  · rintro ⟨s, hs, b, k', hr, hf, rfl, p, ha, ht⟩
    refine ⟨s, hs, ?_⟩
    simp only [hr, hf, List.mem_map, List.mem_filter]
    exact ⟨(p, sp), ⟨mem_awaits.mpr ha, (templateB_iff b p).mpr ht⟩, rfl⟩

/-- **The three rules cover the suspending awaits** (sec-issuspendingawait,
    sec-async-enabling-early-errors): in the trees of a component, an `await` is suspending exactly
    when it is a top-level await, an await in a `$derived(...)` argument, or an await of a template
    expression. -/
theorem suspending_cases (R : Runes) (T : Trees) (frags : List FragOcc) (sp : Span) :
    SuspendingAwait R (sources T frags) sp ↔ TopLevelAwait R (sources T frags) sp ∨
      DerivedAwait R (sources T frags) sp ∨ ∃ f, TemplateAwait (sources T frags) (fun _ => True) f sp := by
  constructor
  · rintro (⟨s, hs, p, ha, h⟩ | ⟨s, hs, hr, p, ha, h⟩)
    · cases hr : s.root with
      | «instance» =>
        rw [hr] at h
        cases h with
        | derived h => exact Or.inr (Or.inl ⟨s, hs, p, ha, h⟩)
        | topLevel h =>
          by_cases hd : ∀ q ∈ p, ¬RuneArg R "$derived" q
          · exact Or.inl ⟨s, hs, hr, p, h, Or.inl ⟨ha, hd⟩⟩
          · refine Or.inr (Or.inl ⟨s, hs, p, ha, ?_⟩)
            have : ∃ q ∈ p, RuneArg R "$derived" q := by
              refine Classical.byContradiction fun hn => hd fun q hq hqd => hn ⟨q, hq, hqd⟩
            obtain ⟨q, hq, hqd⟩ := this
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hq
            exact ⟨pre, q, post, rfl, hqd, fun f hf => (h f (by simp [hf])).1⟩
      | module => rw [hr, module_suspending] at h; exact Or.inr (Or.inl ⟨s, hs, p, ha, h⟩)
      | template b =>
        rw [hr] at h
        cases h with
        | derived h => exact Or.inr (Or.inl ⟨s, hs, p, ha, h⟩)
        | template h =>
          have : ∃ f k, s.frag = some (f, k) := by
            simp only [sources, List.mem_append, List.mem_map, List.mem_flatMap] at hs
            rcases hs with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨fk, _, _, _, rfl⟩
            · cases hr
            · cases hr
            · exact ⟨fk.1, fk.2, rfl⟩
          obtain ⟨f, k, hf⟩ := this
          exact Or.inr (Or.inr ⟨f, s, hs, b, k, hr, hf, trivial, p, ha, h⟩)
    · exact Or.inl ⟨s, hs, hr, p, h, Or.inr ha⟩
  · rintro (⟨s, hs, hr, p, h, ⟨ha, _⟩ | ha⟩ | ⟨s, hs, p, ha, h⟩ | ⟨f, s, hs, b, k, hr, _, _, p, ha, h⟩)
    · exact Or.inl ⟨s, hs, p, ha, by rw [hr]; exact .topLevel h⟩
    · exact Or.inr ⟨s, hs, hr, p, ha, h⟩
    · exact Or.inl ⟨s, hs, p, ha, .derived h⟩
    · exact Or.inl ⟨s, hs, p, ha, by rw [hr]; exact .template h⟩

/-! ## The diagnostics -/

/-- The names of the codes of sec-async-enabling-early-errors. -/
def awaitCodes : List String := ["experimental_async", "legacy_await_invalid", "illegal_await_expression"]

/-- Whether a diagnostic has one of the codes of sec-async-enabling-early-errors. -/
def isAwaitDiag (d : UDiag) : Bool := awaitCodes.contains d.code.name

/-- Every suspending `await` of the trees, in the order of the rules
    (sec-async-enabling-early-errors). -/
def suspendingSpans (R : Runes) (srcs : List Src) : List Span :=
  topAwaits R srcs ++ derivedAwaits R srcs ++ (templateAwaits srcs).map (·.2.2)

/-- **The early errors of sec-async-enabling-early-errors, in their order**: without the option,
    `experimental_async` for every suspending `await`, whatever the mode
    (async.enable.required-tla, async.enable.required-derived, async.enable.required-template,
    async.enable.order); with it, `legacy_await_invalid` for every suspending `await` of a component
    that is not in runes mode (async.enable.runes-only), and then `illegal_await_expression` for the
    template expressions that must not have one (async.enable.illegal-directive), at the span of
    the expression. -/
def awaitDiags (asyncOpt legacy : Bool) (R : Runes) (srcs : List Src) : List UDiag :=
  if asyncOpt then
    (if legacy then (suspendingSpans R srcs).map (fun s => ⟨.base .legacy_await_invalid, s⟩) else []) ++
      (illegalSpans R srcs).map (fun s => ⟨.base .illegal_await_expression, s⟩)
  else (suspendingSpans R srcs).map (fun s => ⟨.base .experimental_async, s⟩)

/-- The rune references of a component: a reference of the analysis that is a rune reference, in
    runes mode (sec-rune-references, sec-runes-legacy-mode). -/
def runesOf (x : SvelteStatic.Ctx) : Runes := fun n sp =>
  x.runeRefs.any (fun r => r.ref.name == n && r.ref.span == sp)

/-- The trees of the component `c` with their roots, for the input `u`. -/
def srcsOf (u : UInput) (c : Component) : List Src := sources (treesOf u.groups) (u.ctx c).frags

/-- The value of `experimental.async` (async.enable.option): the Boolean, or `false` when it is
    missing. (`CheckOptions.ofCompile` compares with the derived `BEq` of `OptValue`, which is an
    opaque constant for the kernel, so nothing can be proved about its answer.) -/
def asyncOption (co : OptValue) : Bool :=
  match (co.get "experimental").get "async" with
  | .bool b => b
  | _ => false

/-- **The check of a component with IsSuspendingAwait on the trees**
    (sec-async-enabling-early-errors, sec-diagnostic-codes): the diagnostics of the unified check
    whose code is not one of `awaitCodes`, then those of `awaitDiags`. -/
def checkAsync (u : UInput) (c : Component) : List UDiag :=
  (checkUnifiedFull u c).filter (fun d => !isAwaitDiag d) ++
    awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
      (runesOf (u.ctx c)) (srcsOf u c)

/-- The first error of the rules for `await`: "a component that violates several reports the first"
    (sec-async-enabling-early-errors). -/
def firstAwait (ds : List UDiag) : Option UDiag := ds.find? isAwaitDiag

/-! ## Theorems -/

theorem name_experimental : (UCode.base .experimental_async).name = "experimental_async" := rfl
theorem name_legacy : (UCode.base .legacy_await_invalid).name = "legacy_await_invalid" := rfl
theorem name_illegal : (UCode.base .illegal_await_expression).name = "illegal_await_expression" := rfl

/-- Closes a goal from a hypothesis that gives a diagnostic of `awaitDiags` a name that is not its
    own. -/
local macro "awaitname " h:ident : tactic =>
  `(tactic| (exfalso; simp [isAwaitDiag, awaitCodes, name_experimental, name_legacy,
    name_illegal] at $h:ident))

theorem mem_suspendingSpans (R : Runes) (T : Trees) (frags : List FragOcc) (sp : Span) :
    sp ∈ suspendingSpans R (sources T frags) ↔ SuspendingAwait R (sources T frags) sp := by
  rw [suspending_cases, suspendingSpans, List.mem_append, List.mem_append, mem_topAwaits,
    mem_derivedAwaits, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨f, k, sp'⟩, h, rfl⟩
    obtain ⟨s, hs, b, k', h1, h2, _, h3⟩ := (mem_templateAwaits _ _ _ _).mp h
    exact ⟨f, s, hs, b, k', h1, h2, trivial, h3⟩
  · rintro ⟨f, s, hs, b, k, h1, h2, _, h3⟩
    exact ⟨(f, k, sp), (mem_templateAwaits _ _ _ _).mpr ⟨s, hs, b, k, h1, h2, rfl, h3⟩, rfl⟩

theorem mem_checkAsync (u : UInput) (c : Component) (d : UDiag) :
    d ∈ checkAsync u c ↔ (d ∈ checkUnifiedFull u c ∧ isAwaitDiag d = false) ∨
      d ∈ awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
        (runesOf (u.ctx c)) (srcsOf u c) := by
  simp [checkAsync]

/-- **Every other rule is unchanged** (sec-diagnostic-codes): a diagnostic with another code is
    reported exactly when the unified check reports it. -/
theorem checkAsync_other (u : UInput) (c : Component) (d : UDiag) (hd : isAwaitDiag d = false) :
    d ∈ checkAsync u c ↔ d ∈ checkUnifiedFull u c := by
  rw [mem_checkAsync]
  constructor
  · rintro (h | h)
    · exact h.1
    · exfalso
      unfold awaitDiags at h
      split at h
      · rw [List.mem_append] at h
        rcases h with h | h
        · split at h
          · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; awaitname hd
          · cases h
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; awaitname hd
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; awaitname hd
  · exact fun h => Or.inl ⟨h, hd⟩

/-- A diagnostic of `checkAsync` with one of the codes of sec-async-enabling-early-errors is a
    diagnostic of `awaitDiags`. -/
theorem checkAsync_await (u : UInput) (c : Component) (d : UDiag) (hd : isAwaitDiag d = true) :
    d ∈ checkAsync u c ↔
      d ∈ awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
        (runesOf (u.ctx c)) (srcsOf u c) := by
  rw [mem_checkAsync]; simp [hd]

/-- `experimental.async` of a component (async.enable.option). -/
def asyncOn (u : UInput) (_ : Component) : Prop := asyncOption u.compileOptions = true

/-- The suspending awaits of a component (sec-issuspendingawait). -/
def Suspends (u : UInput) (c : Component) (sp : Span) : Prop :=
  SuspendingAwait (runesOf (u.ctx c)) (srcsOf u c) sp

/-- **`experimental_async`, exactly** (async.enable.required-tla, async.enable.required-derived,
    async.enable.required-template, async.enable.order): a diagnostic with this code is reported at
    a span exactly when the option is not `true` and the component has a suspending `await` there,
    in either mode. -/
theorem experimental_iff (u : UInput) (c : Component) (sp : Span) :
    (∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp) ↔
      ¬asyncOn u c ∧ Suspends u c sp := by
  have key : (∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp) ↔
      ∃ d ∈ awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
        (runesOf (u.ctx c)) (srcsOf u c), d.code.name = "experimental_async" ∧ d.span = sp := by
    constructor
    · rintro ⟨d, hd, hn, hs⟩
      exact ⟨d, (checkAsync_await u c d (by simp [isAwaitDiag, awaitCodes, hn])).mp hd, hn, hs⟩
    · rintro ⟨d, hd, hn, hs⟩
      exact ⟨d, (checkAsync_await u c d (by simp [isAwaitDiag, awaitCodes, hn])).mpr hd, hn, hs⟩
  rw [key]
  unfold asyncOn Suspends awaitDiags
  rw [srcsOf, ← mem_suspendingSpans]
  cases (asyncOption u.compileOptions) with
  | true =>
    simp only [↓reduceIte, not_true_eq_false, false_and, iff_false]
    rintro ⟨d, hd, hn, -⟩
    rw [List.mem_append] at hd
    rcases hd with h | h
    · split at h
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; awaitname hn
      · cases h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; awaitname hn
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_and, List.mem_map]
    constructor
    · rintro ⟨d, ⟨s, hs, rfl⟩, -, rfl⟩; exact hs
    · intro h; exact ⟨_, ⟨sp, h, rfl⟩, rfl, rfl⟩

/-- **async.enable.required-tla**: without the option, a top-level `await` or a top-level `for await`
    statement of the instance script, not inside a `$derived(...)` argument, is an error with the code
    `experimental_async`. -/
theorem required_tla (u : UInput) (c : Component) (sp : Span) (ho : ¬asyncOn u c)
    (h : TopLevelAwait (runesOf (u.ctx c)) (srcsOf u c) sp) :
    ∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp :=
  (experimental_iff u c sp).mpr ⟨ho, (suspending_cases _ _ _ sp).mpr (Or.inl h)⟩

/-- **async.enable.required-derived, in a component**: without the option, an `await` in the argument
    of a `$derived(...)` call in either script or in the template, with no function in between, is
    an error with the code `experimental_async`. -/
theorem required_derived (u : UInput) (c : Component) (sp : Span) (ho : ¬asyncOn u c)
    (h : DerivedAwait (runesOf (u.ctx c)) (srcsOf u c) sp) :
    ∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp :=
  (experimental_iff u c sp).mpr ⟨ho, (suspending_cases _ _ _ sp).mpr (Or.inr (Or.inl h))⟩

/-- **async.enable.required-template**: without the option, a suspending `await` of the tree of an
    expression at any position of the template (`Position`: of the listed positions, and of the
    directives and attachments that never accept one) is an error with the code
    `experimental_async`. -/
theorem required_template (u : UInput) (c : Component) (ho : ¬asyncOn u c) {v : FragVisit}
    (hv : v ∈ fragVisits (u.ctx c).st c) {n : Node} (hn : n ∈ v.nodes) {js : Js} {k : PosKind}
    (hp : Position n js k) {e : Es} (he : e ∈ (treesOf u.groups).tmpl js) {p : List Step} {a : Es}
    {sp : Span} (ha : At e p (.await a sp)) (hs : InTemplateExpr (k == .binding) p) :
    ∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp := by
  obtain ⟨f, hf, rfl, hpl, hk⟩ := (frags_position _ c js k).mpr ⟨v, hv, n, hn, hp⟩
  refine (experimental_iff u c sp).mpr ⟨ho, Or.inl
    ⟨{ root := .template (k == .binding), tree := e, frag := some (f, k) }, ?_, p, ⟨a, ha⟩, .template hs⟩⟩
  simp only [srcsOf, sources, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨(f, k), mem_templateExprs.mpr ⟨hf, hpl, hk⟩, e, he, rfl⟩

/-- **async.enable.order**: without the option, no diagnostic has the code `legacy_await_invalid` or
    `illegal_await_expression`, in either mode; and if the component has a suspending `await`, the
    first error of the rules for `await` has the code `experimental_async`, in either mode. -/
theorem order_option_first (u : UInput) (c : Component) (ho : ¬asyncOn u c) :
    (∀ d ∈ checkAsync u c, isAwaitDiag d = true → d.code.name = "experimental_async") ∧
      ((∃ sp, Suspends u c sp) →
        ∃ d, firstAwait (checkAsync u c) = some d ∧ d.code.name = "experimental_async") := by
  have h1 : ∀ d ∈ checkAsync u c, isAwaitDiag d = true → d.code.name = "experimental_async" := by
    intro d hd ha
    rw [checkAsync_await u c d ha] at hd
    unfold asyncOn at ho
    rw [Bool.not_eq_true] at ho
    unfold awaitDiags at hd
    simp only [ho, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hd
    obtain ⟨s, _, rfl⟩ := hd; rfl
  refine ⟨h1, ?_⟩
  rintro ⟨sp, h⟩
  obtain ⟨d, hd, hn, -⟩ := (experimental_iff u c sp).mpr ⟨ho, h⟩
  have ha : isAwaitDiag d = true := by simp [isAwaitDiag, awaitCodes, hn]
  cases hf : firstAwait (checkAsync u c) with
  | none => exact absurd ha (by simpa using List.find?_eq_none.mp hf d hd)
  | some d' => exact ⟨d', rfl, h1 d' (List.mem_of_find?_eq_some hf) (List.find?_some hf)⟩

/-- **async.enable.runes-only**: a diagnostic with the code `legacy_await_invalid` is reported at a
    span exactly when the option is `true`, the component is not in runes mode, and it has a
    suspending `await` there. The awaits of async.enable.illegal-directive are among them, since
    `Suspends` covers every template expression. -/
theorem runes_only_iff (u : UInput) (c : Component) (sp : Span) :
    (∃ d ∈ checkAsync u c, d.code.name = "legacy_await_invalid" ∧ d.span = sp) ↔
      asyncOn u c ∧ (u.ctx c).mode ≠ .runes ∧ Suspends u c sp := by
  have key : (∃ d ∈ checkAsync u c, d.code.name = "legacy_await_invalid" ∧ d.span = sp) ↔
      ∃ d ∈ awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
        (runesOf (u.ctx c)) (srcsOf u c), d.code.name = "legacy_await_invalid" ∧ d.span = sp := by
    constructor
    · rintro ⟨d, hd, hn, hs⟩
      exact ⟨d, (checkAsync_await u c d (by simp [isAwaitDiag, awaitCodes, hn])).mp hd, hn, hs⟩
    · rintro ⟨d, hd, hn, hs⟩
      exact ⟨d, (checkAsync_await u c d (by simp [isAwaitDiag, awaitCodes, hn])).mpr hd, hn, hs⟩
  rw [key]
  unfold asyncOn Suspends awaitDiags
  rw [srcsOf, ← mem_suspendingSpans]
  have nl : ∀ d : UDiag, d ∈ (illegalSpans (runesOf (u.ctx c)) (sources (treesOf u.groups) (u.ctx c).frags)).map
      (fun s => (⟨.base .illegal_await_expression, s⟩ : UDiag)) →
      d.code.name ≠ "legacy_await_invalid" := by
    intro d h hn
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    awaitname hn
  cases (asyncOption u.compileOptions) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false, List.mem_map]
    rintro ⟨d, ⟨s, _, rfl⟩, hn, -⟩; awaitname hn
  | true =>
    simp only [↓reduceIte, true_and, List.mem_append]
    cases hm : (u.ctx c).mode with
    | runes =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
        false_or, ne_eq, not_true_eq_false, false_and, iff_false]
      rintro ⟨d, hd, hn, -⟩; exact nl d hd hn
    | legacy =>
      simp only [decide_true, ↓reduceIte, List.mem_map, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      constructor
      · rintro ⟨d, ⟨s, hs, rfl⟩ | hd, hn, h⟩
        · cases h; exact hs
        · exact absurd hn (nl d (List.mem_map.mpr hd))
      · intro h; exact ⟨_, Or.inl ⟨sp, h, rfl⟩, rfl, rfl⟩

/-- **In legacy mode with the option, `legacy_await_invalid` comes first** (async.enable.runes-only:
    "this includes the suspending await expressions of async.enable.illegal-directive"): if the
    component has any suspending `await`, the first error of the rules for `await` has this code. -/
theorem runes_only_first (u : UInput) (c : Component) (ho : asyncOn u c)
    (hm : (u.ctx c).mode ≠ .runes) (h : ∃ sp, Suspends u c sp) :
    ∃ d, firstAwait (checkAsync u c) = some d ∧ d.code.name = "legacy_await_invalid" := by
  obtain ⟨sp, h⟩ := h
  have hm' : (u.ctx c).mode = .legacy := by cases hx : (u.ctx c).mode <;> simp_all
  unfold asyncOn at ho
  unfold Suspends at h
  rw [srcsOf, ← mem_suspendingSpans] at h
  unfold firstAwait checkAsync
  rw [List.find?_append]
  have h0 : ((checkUnifiedFull u c).filter (fun d => !isAwaitDiag d)).find? isAwaitDiag = none := by
    rw [List.find?_eq_none]; intro d hd; simpa using (List.mem_filter.mp hd).2
  rw [h0, Option.none_or]
  unfold awaitDiags
  simp only [ho, hm', decide_true, ↓reduceIte]
  cases hl : suspendingSpans (runesOf (u.ctx c)) (srcsOf u c) with
  | nil => rw [srcsOf] at hl; rw [hl] at h; cases h
  | cons a l =>
    refine ⟨⟨.base .legacy_await_invalid, a⟩, ?_, rfl⟩
    simp only [List.map_cons, List.cons_append]
    rw [List.find?_cons_of_pos]
    rfl

/-- **async.enable.illegal-directive**: a diagnostic with the code `illegal_await_expression` is
    reported at a span exactly when the option is `true` and an expression with that span at a
    position that never accepts a suspending `await` (`Position` with the kind `banned`: `use:`,
    `transition:`, `in:`, `out:`, `animate:`, attachments; or `binding`: `bind:`) contains one, in the
    sense of sec-issuspendingawait step 2.a: with no function between the `await` and the
    expression, except the arrow functions that are the getter or the setter of the function
    binding, and no argument of a `$derived(...)` call, which would be the root of the `await`
    instead (step 2.b; `accessor_derived`). The one exception is a `bind:` expression that is itself
    an `await` expression (`IsBindTarget`), which gets `bind_invalid_expression` instead. -/
theorem illegal_iff (u : UInput) (c : Component) (sp : Span) :
    (∃ d ∈ checkAsync u c, d.code.name = "illegal_await_expression" ∧ d.span = sp) ↔
      asyncOn u c ∧ ∃ v ∈ fragVisits (u.ctx c).st c, ∃ n ∈ v.nodes, ∃ js k, Position n js k ∧
        k ≠ .allowed ∧ js.span = sp ∧ ∃ e ∈ (treesOf u.groups).tmpl js, ∃ p a asp,
          At e p (.await a asp) ∧ InTemplateExpr (k == .binding) p ∧
            (∀ q ∈ p, ¬RuneArg (runesOf (u.ctx c)) "$derived" q) ∧ ¬IsBindTarget k p := by
  have key : (∃ d ∈ checkAsync u c, d.code.name = "illegal_await_expression" ∧ d.span = sp) ↔
      asyncOn u c ∧ sp ∈ illegalSpans (runesOf (u.ctx c)) (srcsOf u c) := by
    unfold asyncOn
    constructor
    · rintro ⟨d, hd, hn, rfl⟩
      rw [checkAsync_await u c d (by simp [isAwaitDiag, awaitCodes, hn])] at hd
      unfold awaitDiags at hd
      split at hd
      · rename_i ho
        refine ⟨ho, ?_⟩
        rw [List.mem_append] at hd
        rcases hd with h | h
        · split at h
          · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; awaitname hn
          · cases h
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h; exact hs
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hd; awaitname hn
    · rintro ⟨ho, h⟩
      refine ⟨⟨.base .illegal_await_expression, sp⟩, ?_, rfl, rfl⟩
      rw [checkAsync_await u c _ rfl]
      unfold awaitDiags
      simp only [ho, ↓reduceIte, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨sp, h, rfl⟩)
  rw [key, mem_illegalSpans]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨s, hs, b, f, k, hr, hf, hk, rfl, p, asp, ⟨a, ha⟩, ht, hd, hb⟩
    simp only [srcsOf, sources, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    rcases hs with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨fk, hfk, e, he, rfl⟩
    · cases hr
    · cases hr
    · cases hf; cases hr
      obtain ⟨h1, h2, h3⟩ := mem_templateExprs.mp hfk
      obtain ⟨v, hv, n, hn, hp⟩ := (frags_position _ c f.js k).mp ⟨f, h1, rfl, h2, h3⟩
      exact ⟨v, hv, n, hn, f.js, k, hp, hk, rfl, e, he, p, a, asp, ha, ht, hd, hb⟩
  · rintro ⟨v, hv, n, hn, js, k, hp, hk, hsp, e, he, p, a, asp, ha, ht, hd, hb⟩
    obtain ⟨f, hf, rfl, hpl, hkf⟩ := (frags_position _ c js k).mpr ⟨v, hv, n, hn, hp⟩
    refine ⟨{ root := .template (k == .binding), tree := e, frag := some (f, k) }, ?_, _, f, k, rfl,
      rfl, hk, hsp, p, asp, ⟨a, ha⟩, ht, hd, hb⟩
    simp only [srcsOf, sources, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨(f, k), mem_templateExprs.mpr ⟨hf, hpl, hkf⟩, e, he, rfl⟩

/-- **async.enable.option and the acceptance of async.suspending.positions**: with the option, in a
    component in runes mode, the rules for `await` report nothing exactly when no `await` is in an
    expression of a `use:`, `transition:`, `in:`, `out:`, `animate:` or `bind:` directive or of an
    attachment (sec-issuspendingawait step 2.a), except as the whole expression of a `bind:`
    directive, which bind.early.expression rejects. So every suspending `await` of the instance
    script, of a `$derived(...)` argument and of the other positions of the template is accepted. -/
theorem accepted_iff (u : UInput) (c : Component) (ho : asyncOn u c) (hm : (u.ctx c).mode = .runes) :
    (∀ d ∈ checkAsync u c, isAwaitDiag d = false) ↔
      ∀ v ∈ fragVisits (u.ctx c).st c, ∀ n ∈ v.nodes, ∀ js k, Position n js k → k ≠ .allowed →
        ∀ e ∈ (treesOf u.groups).tmpl js, ∀ p a asp, At e p (.await a asp) →
          InTemplateExpr (k == .binding) p →
            (∀ q ∈ p, ¬RuneArg (runesOf (u.ctx c)) "$derived" q) → IsBindTarget k p := by
  constructor
  · intro h v hv n hn js k hp hk e he p a asp ha ht hda
    refine Classical.byContradiction fun hb => ?_
    obtain ⟨d, hd, hn', -⟩ := (illegal_iff u c js.span).mpr
      ⟨ho, v, hv, n, hn, js, k, hp, hk, rfl, e, he, p, a, asp, ha, ht, hda, hb⟩
    have := h d hd
    simp [isAwaitDiag, awaitCodes, hn'] at this
  · intro h d hd
    cases ha : isAwaitDiag d with
    | false => rfl
    | true =>
      exfalso
      simp only [isAwaitDiag, awaitCodes, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with hn | hn | hn
      · exact ((experimental_iff u c d.span).mp ⟨d, hd, hn, rfl⟩).1 ho
      · exact ((runes_only_iff u c d.span).mp ⟨d, hd, hn, rfl⟩).2.1 hm
      · obtain ⟨-, v, hv, n, hnn, js, k, hp, hk, -, e, he, p, a, asp, ha, ht, hda, hb⟩ :=
          (illegal_iff u c d.span).mp ⟨d, hd, hn, rfl⟩
        exact hb (h v hv n hnn js k hp hk e he p a asp ha ht hda)

/-- **async.enable.non-suspending**: if no `await` of the component is a suspending await expression
    (`Suspends`; `function_nonsuspending`, `derived_by_nonsuspending` and `module_suspending` decide
    the cases that the requirement lists), no diagnostic has one of the three codes, whatever the
    option and the mode. -/
theorem nonsuspending_accepted (u : UInput) (c : Component) (h : ∀ sp, ¬Suspends u c sp) :
    ∀ d ∈ checkAsync u c, isAwaitDiag d = false := by
  intro d hd
  cases ha : isAwaitDiag d with
  | false => rfl
  | true =>
    exfalso
    simp only [isAwaitDiag, awaitCodes, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with hn | hn | hn
    · exact h _ ((experimental_iff u c d.span).mp ⟨d, hd, hn, rfl⟩).2
    · exact h _ ((runes_only_iff u c d.span).mp ⟨d, hd, hn, rfl⟩).2.2
    · obtain ⟨-, v, hv, n, hnn, js, k, hp, -, -, e, he, p, a, asp, ha, ht, -, -⟩ :=
        (illegal_iff u c d.span).mp ⟨d, hd, hn, rfl⟩
      obtain ⟨f, hf, rfl, hpl, hk⟩ := (frags_position _ c js k).mpr ⟨v, hv, n, hnn, hp⟩
      refine h asp (Or.inl ⟨{ root := .template (k == .binding), tree := e, frag := some (f, k) },
        ?_, p, ⟨a, ha⟩, .template ht⟩)
      simp only [srcsOf, sources, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨(f, k), mem_templateExprs.mpr ⟨hf, hpl, hk⟩, e, he, rfl⟩

/-- An `await` that async.enable.non-suspending lists, by its ancestors `p` in a tree with the root
    `w`: it is in a function `f` that is not an arrow-function accessor of a function binding (an
    async function of a script or of the template, the callback of `$derived.by`), with no
    `$derived(...)` argument between them; or it is in the module script, outside every
    `$derived(...)` argument. -/
inductive Listed (R : Runes) : Root → List Step → Prop
  | inFunction {w : Root} {pre post : List Step} {f : Step} : IsFunction f.node →
      (∀ b, w = .template b → ¬IsAccessor b f post) → (∀ q ∈ pre, ¬RuneArg R "$derived" q) →
      Listed R w (pre ++ f :: post)
  | inModule {p : List Step} : (∀ q ∈ p, ¬RuneArg R "$derived" q) → Listed R .module p

/-- **The awaits that async.enable.non-suspending lists are not suspending.** -/
theorem listed_nonsuspending {R : Runes} {w : Root} {p : List Step} (h : Listed R w p) :
    ¬Suspending R w p := by
  cases h with
  | inFunction h1 h2 h3 => exact function_nonsuspending R w h1 h2 h3
  | inModule h =>
    rw [module_suspending]
    rintro ⟨pre, q, post, rfl, hq, -⟩
    exact h q (by simp) hq

/-- **async.enable.non-suspending, on the source**: a component whose `await` expressions are all of
    the listed kinds, and whose `for await` statements are not at the top level of the instance
    script, gets none of the three errors, whatever the option and the mode. -/
theorem listed_accepted (u : UInput) (c : Component)
    (h : ∀ s ∈ srcsOf u c, ∀ p sp, AwaitAt s p sp → Listed (runesOf (u.ctx c)) s.root p)
    (hf : ∀ s ∈ srcsOf u c, s.root = .instance → ∀ p sp, ForAwaitAt s p sp →
      ¬TopLevel (runesOf (u.ctx c)) p) :
    ∀ d ∈ checkAsync u c, isAwaitDiag d = false := by
  refine nonsuspending_accepted u c ?_
  rintro sp (⟨s, hs, p, ha, hsu⟩ | ⟨s, hs, hr, p, ha, ht⟩)
  · exact listed_nonsuspending (h s hs p sp ha) hsu
  · exact hf s hs hr p sp ha ht

/-! ## The option (async.enable.option) -/

theorem asyncOption_iff (co : OptValue) :
    asyncOption co = true ↔ (co.get "experimental").get "async" = .bool true := by
  unfold asyncOption
  split
  · rename_i b h; rw [h]; cases b <;> simp
  · rename_i h
    refine iff_of_false (by simp) fun h' => h true h'

/-- **`experimental.async` defaults to `false`** (async.enable.option): the option is on exactly when
    the compile options have the Boolean `true` for it; when the options, `experimental` or its
    property `async` are missing, it is off. -/
theorem option_iff (u : UInput) (c : Component) :
    asyncOn u c ↔ (u.compileOptions.get "experimental").get "async" = .bool true :=
  asyncOption_iff _

theorem option_default (u : UInput) (c : Component)
    (h : ((u.compileOptions.get "experimental").get "async").isDefined = false) : ¬asyncOn u c := by
  rw [option_iff]; intro h'; rw [h'] at h; cases h

/-- A value that ValidateCompileOptions accepts for `experimental` has no `async` or a Boolean one
    (options.compile.invalid-value). -/
theorem experimental_boolean {v : OptValue} {w : List AnyCode}
    (hw : Options.checkValue .experimental v = .ok w) :
    (v.get "async").isDefined = false ∨ ∃ b, v.get "async" = .bool b := by
  unfold Options.checkValue at hw
  split at hw
  · rename_i hdv
    cases v <;> first | (left; rfl) | (cases hdv)
  · simp only [Options.validateFlat] at hw
    split at hw
    · split at hw
      · cases hw
      · split at hw
        · cases hw
        · rename_i ps _ _ hnv
          have hrow : ¬(((OptValue.object ps).get "async").isDefined &&
              !Options.accepts .bool ((OptValue.object ps).get "async")) = true := by
            intro hb
            exact hnv (List.any_eq_true.mpr ⟨("async", .bool), by simp [Options.experimentalRows], hb⟩)
          generalize (OptValue.object ps).get "async" = b at hrow ⊢
          cases b with
          | bool b => exact Or.inr ⟨b, rfl⟩
          | undefined => exact Or.inl rfl
          | _ => exact absurd rfl hrow
    · cases hw

/-- **`experimental.async` is a Boolean** (async.enable.option, options.compile.invalid-value): if
    ValidateCompileOptions accepts the options object, the option is missing or is a Boolean. -/
theorem option_boolean (co : OptValue) {ws : List AnyCode} (h : Options.validate co = .ok ws) :
    ((co.get "experimental").get "async").isDefined = false ∨
      ∃ b, (co.get "experimental").get "async" = .bool b := by
  have hrow : ∃ w, Options.checkValue .experimental (co.get "experimental") = .ok w := by
    unfold Options.validate at h
    split at h
    · split at h
      · cases h
      · rename_i ps _
        cases hf : Options.topRows.foldlM (fun acc (x : String × Options.Accept) => do
            let w ← Options.checkValue x.2 ((OptValue.object ps).get x.1)
            pure (acc ++ w)) [] with
        | error e => simp only [hf] at h; cases h
        | ok v =>
          exact foldlM_ok_all (fun x : String × Options.Accept =>
            Options.checkValue x.2 ((OptValue.object ps).get x.1)) Options.topRows [] v hf
            ("experimental", .experimental) (by simp [Options.topRows])
    · cases h
  obtain ⟨w, hw⟩ := hrow
  exact experimental_boolean hw

/-- **The same for the options of `compileModule`** (async.enable.option, sec-svelte-modules). -/
theorem module_option_boolean (co : OptValue) {ws : List AnyCode} (h : validateModule co = .ok ws) :
    ((co.get "experimental").get "async").isDefined = false ∨
      ∃ b, (co.get "experimental").get "async" = .bool b := by
  unfold validateModule at h
  split at h
  · split at h
    · cases h
    · rename_i ps _
      cases hf : moduleRows.foldlM (fun acc (x : String × Options.Accept) => do
          let w ← Options.checkValue x.2 ((OptValue.object ps).get x.1)
          pure (acc ++ w)) [] with
      | error e => simp only [hf] at h; cases h
      | ok v =>
        obtain ⟨w, hw⟩ := foldlM_ok_all (fun x : String × Options.Accept =>
          Options.checkValue x.2 ((OptValue.object ps).get x.1)) moduleRows [] v hf
          ("experimental", .experimental) (by simp [moduleRows, moduleRowNames, Options.topRows])
        exact experimental_boolean hw
  · cases h

/-! ## Svelte modules -/

/-- The rune references of a Svelte module with the statements `roots` (sec-rune-references): the
    references of the scope analysis with the name of a rune that resolve to no declaration of the
    module. A parameter may have such a name (scope.dollar.params-exempt), and then a call of it is
    not a rune call. -/
def moduleRunes (roots : List Es) : Runes :=
  let A := analyze roots
  let ds := decls A
  let free := (refs A).filter (fun r => Rune.baseNames.contains r.name && (r.resolved ds).isNone)
  fun n sp => free.any (fun r => r.name == n && r.sp == sp)

/-- **`moduleRunes` holds exactly at the free references with the name of a rune**
    (sec-rune-references, scope.dollar.params-exempt). -/
theorem moduleRunes_iff (roots : List Es) (n : String) (sp : Span) :
    moduleRunes roots n sp = true ↔ n ∈ Rune.baseNames ∧
      ∃ r ∈ refs (analyze roots), r.name = n ∧ r.sp = sp ∧
        r.resolved (decls (analyze roots)) = none := by
  unfold moduleRunes
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
    Option.isNone_iff_eq_none, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨hr, hb, hn⟩, rfl, rfl⟩; exact ⟨hb, r, hr, rfl, rfl, hn⟩
  · rintro ⟨hb, r, hr, rfl, rfl, hn⟩; exact ⟨r, ⟨hr, hb, hn⟩, rfl, rfl⟩

/-- **A call of a declaration named `$derived` is not a rune call** (async.enable.required-derived,
    scope.dollar.params-exempt): if every reference of the module at the span of the callee resolves
    to a declaration, such as a parameter, the call is not a `$derived(...)` call of
    sec-issuspendingawait step 2.b. -/
theorem declared_not_rune (roots : List Es) {n rune : String} {isp sp : Span} {args : List Es}
    {o : Bool} {sl : Slot}
    (h : ∀ r ∈ refs (analyze roots), r.sp = isp → (r.resolved (decls (analyze roots))).isSome = true) :
    ¬RuneArg (moduleRunes roots) rune ⟨.call (.ident n isp) args o sp, sl⟩ := by
  rintro ⟨isp', _, _, _, heq, hr⟩
  cases heq
  obtain ⟨-, r, hr, -, hs, hn⟩ := (moduleRunes_iff _ _ _).mp hr
  have := h r hr hs
  rw [hn] at this; cases this

/-- The trees of a Svelte module (sec-issuspendingawait step 2.b). -/
def moduleSrcs (m : ModuleInput) : List Src := m.roots.map (fun e => { root := .module, tree := e })

/-- **The check of a Svelte module with IsSuspendingAwait on the tree**
    (async.enable.required-derived, sec-svelte-modules-early-errors): the diagnostics of
    `checkModuleFull` whose code is not one of `awaitCodes`, and, when the options are valid, those
    of `awaitDiags` (a Svelte module is in runes mode). -/
def checkAsyncModule (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String) :
    List UDiag :=
  (checkModuleFull m side co filtered).filter (fun d => !isAwaitDiag d) ++
    match validateModule co with
    | .error _ => []
    | .ok _ => awaitDiags (asyncOption co) false (moduleRunes m.roots) (moduleSrcs m)

/-- **async.enable.required-derived, in a Svelte module**: with valid compile options, a diagnostic
    with one of the three codes is reported at a span exactly when the option is not `true` and an
    `await` with that span is in the argument of a `$derived(...)` call with no function in between,
    where `$derived` is a rune reference (`moduleRunes_iff`), not a parameter with that name;
    its code is `experimental_async`. An `await` at the top level of the module or in a function is
    accepted (async.enable.non-suspending). -/
theorem module_iff (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String)
    {ws : List AnyCode} (hv : validateModule co = .ok ws) (d : UDiag) (ha : isAwaitDiag d = true) :
    d ∈ checkAsyncModule m side co filtered ↔ (co.get "experimental").get "async" ≠ .bool true ∧
      d.code = .base .experimental_async ∧
        ∃ r ∈ m.roots, ∃ p a, At r p (.await a d.span) ∧ InDerivedArg (moduleRunes m.roots) p := by
  have hb := asyncOption_iff co
  have ht : templateAwaits (moduleSrcs m) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    rintro ⟨f, k, sp⟩ h
    obtain ⟨s, hs, b, _, hr, _⟩ := (mem_templateAwaits _ _ _ _).mp h
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
    cases hr
  have hi : illegalSpans (moduleRunes m.roots) (moduleSrcs m) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro sp h
    obtain ⟨s, hs, b, _, _, hr, _⟩ := (mem_illegalSpans _ _ _).mp h
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
    cases hr
  have hp : topAwaits (moduleRunes m.roots) (moduleSrcs m) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro sp h
    obtain ⟨s, hs, hr, _⟩ := (mem_topAwaits _ _ _).mp h
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
    cases hr
  unfold checkAsyncModule
  simp only [hv, List.mem_append, List.mem_filter, ha, Bool.not_true, Bool.false_eq_true, and_false,
    false_or]
  unfold awaitDiags suspendingSpans
  rw [ht, hp, hi]
  simp only [List.nil_append, List.map_nil, List.append_nil, Bool.false_eq_true,
    ↓reduceIte]
  split
  · rename_i ho
    simp only [List.not_mem_nil, false_iff]
    exact fun h => h.1 (hb.mp ho)
  · rename_i ho
    rw [List.mem_map]
    constructor
    · rintro ⟨sp, hs, rfl⟩
      obtain ⟨s, hs, p, ⟨a, ha⟩, hd⟩ := (mem_derivedAwaits _ _ _).mp hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      exact ⟨fun h => ho (hb.mpr h), rfl, e, he, p, a, ha, hd⟩
    · rintro ⟨-, hc, r, hr, p, a, hat, hd⟩
      refine ⟨d.span, (mem_derivedAwaits _ _ _).mpr
        ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, p, ⟨a, hat⟩, hd⟩, ?_⟩
      cases d; simp only at hc; subst hc; rfl

/-- **Every other rule of a Svelte module is unchanged** (sec-svelte-modules-early-errors). -/
theorem module_other (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String)
    (d : UDiag) (ha : isAwaitDiag d = false) (h : d ∈ checkModuleFull m side co filtered) :
    d ∈ checkAsyncModule m side co filtered := by
  unfold checkAsyncModule
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [ha]⟩)

end SvelteStatic.Pkg08Async01
