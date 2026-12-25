/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: the placement of declaration tags
  (decl.placement), the components whose templates consist of text, expression tags, declaration tags
  and the constructs that contain fragments.

  `Tagged` says what such a component is: every node of every fragment is `Allowed`. A fragment can be
  the root fragment, the content of a regular element, a component, `svelte:component`,
  `svelte:self`, `svelte:element`, `svelte:boundary` or `svelte:head`, and every branch of a block, at
  any depth.
  `tagged_errors` proves that `check` reports no error on it, except that of decl.legacy.

  The lemmas for the rules about scripts and names are those of `Pkg16SpecialElements02Calm` and
  `Pkg91AnnexBLegacy01Accept`, which exclude declaration tags, for this condition.
-/
import SvelteStatic.Pkg16SpecialElements02Accept

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainName kind_beq starts_of starts_dd base_rune flatMap_nil
  filterMap_nil filter_nil)
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression)
open SvelteStatic.Pkg16SpecialElements02 (TitleElement)

/-- No white space follows the `{` of the block with the span `sp` (if.opening-whitespace and the
    same clauses of the other blocks). -/
def NoSpace (c : Component) (sp : Span) : Prop :=
  (charAt c.source (sp.start + 1)).any isJsWhitespace = false

/-- `svelte:self` is inside an if, each or snippet block or the content of a component element
    (legacy.svelte-self.early.placement). -/
def selfAllowed (anc : List Anc) : Bool :=
  anc.any (fun
    | .block k => k == .if_ || k == .each || k == .snippet
    | .element f _ _ => Ctx.isComponentForm f)

/-- An element that contains a fragment in which tags are allowed (decl.placement), in the fragment
    `v`: a regular element, a component, `svelte:component`, `svelte:self` where it is allowed
    (legacy.svelte-self.early.placement), `svelte:element`, `svelte:boundary` or `svelte:head`. It has
    no attributes, except `this` of `svelte:element` and `svelte:component` (the rules about attributes
    are other clauses); it is not a title element; and a component has no snippet `children`, which
    excludes other content (snippet.props.conflict), and no child with a `slot` attribute (Annex B). -/
inductive Container (v : FragVisit) (e : Element) : Prop where
  | regular : e.form = .regular → e.attributes = [] → ¬ TitleElement v.ancestors e → Container v e
  | component : e.form = .component → e.attributes = [] →
      (∀ b, .snippetBlock b ∈ e.children → b.name.name ≠ "children") →
      (∀ e', .element e' ∈ e.children → ∀ a, .attribute a ∈ e'.attributes → a.name ≠ "slot") →
      Container v e
  | svelteComponent {a : Attribute} : e.form = .special .component → e.attributes = [.attribute a] →
      a.name = "this" → SingleExpression a.value →
      (∀ b, .snippetBlock b ∈ e.children → b.name.name ≠ "children") →
      (∀ e', .element e' ∈ e.children → ∀ a, .attribute a ∈ e'.attributes → a.name ≠ "slot") →
      Container v e
  | self : e.form = .special .self → e.attributes = [] → selfAllowed v.ancestors = true →
      (∀ b, .snippetBlock b ∈ e.children → b.name.name ≠ "children") →
      (∀ e', .element e' ∈ e.children → ∀ a, .attribute a ∈ e'.attributes → a.name ≠ "slot") →
      Container v e
  | dynamic {a : Attribute} : e.form = .special .element → e.attributes = [.attribute a] →
      a.name = "this" → SingleExpression a.value → Container v e
  | boundary : e.form = .special .boundary → e.attributes = [] → Container v e
  | head : e.form = .special .head → e.attributes = [] → v.kind = .root → Container v e

/-- The nodes of the template: texts, expression tags, **declaration tags**, and the elements and
    blocks that contain a fragment in which tags are allowed (decl.placement). -/
inductive Allowed (st : JsStatic) (c : Component) (v : FragVisit) : Node → Prop where
  | text (t) : Allowed st c v (.text t)
  | expression (t) : Allowed st c v (.expressionTag t)
  | declaration (t) : Allowed st c v (.declarationTag t)
  | element {e} : Container v e → Allowed st c v (.element e)
  | ifBlock {b} : (∀ br ∈ b.branches, NoSpace c br.span) → Allowed st c v (.ifBlock b)
  | each {b} : NoSpace c b.span → (b.context = none → b.key = none) →
      (∀ p, b.context = some p → ∀ i ∈ st.boundNames p, i.name.startsWith "$" = false) →
      Allowed st c v (.eachBlock b)
  | await {b} : NoSpace c b.span → (∀ cl, b.thenClause = some cl → NoSpace c cl.span) →
      (∀ cl, b.catchClause = some cl → NoSpace c cl.span) → Allowed st c v (.awaitBlock b)
  | key {b} : NoSpace c b.span → Allowed st c v (.keyBlock b)
  | snippet {b} : NoSpace c b.span → Allowed st c v (.snippetBlock b)

/-- The elements of the template, at any depth (sec-fragments). -/
def elements (st : JsStatic) (c : Component) : List Element :=
  (fragVisits st c).flatMap (fun v => v.nodes.filterMap (fun | .element e => some e | _ => none))

/-- The elements `svelte:head` of the template (svelte-head.duplicate). -/
def heads (st : JsStatic) (c : Component) : List Element :=
  (elements st c).filter (·.form == .special .head)

/-- **A component whose fragments contain only allowed nodes**, with any number of declaration tags in
    any of its fragments. The other conditions exclude the errors that the JavaScript of the
    component causes wherever it is, which are the subject of other clauses: it has no scripts, styles
    or `<svelte:options>`; its references have plain names and are not assignments to a binding of the
    template; its expressions declare no name with `$` and none twice, have no `await` outside
    functions, no class name with `$` and no label `$`; no scope declares a name twice; there is at
    most one `svelte:head`. -/
structure Tagged (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop where
  scripts : c.scripts = []
  styles : c.styles = []
  options : c.options = []
  names : ∀ r ∈ refOccs syn st c, PlainName r.name
  assigned : ∀ r ∈ refOccs syn st c, r.ref.role ≠ .read → r.binding = none
  declared : ∀ f ∈ fragOccs st c, ∀ b ∈ syn.declarations f.js, b.name.startsWith "$" = false
  once : ∀ f ∈ fragOccs st c, Ctx.scopeDuplicates st.declScope
    ((syn.declarations f.js).filter (fun b => b.depth > 0 && b.form != .var_)) = []
  await : ∀ f ∈ fragOccs st c, syn.topLevelAwait f.js = false
  classes : ∀ f ∈ fragOccs st c, ∀ i ∈ st.classNames f.js, i.name.startsWith "$" = false
  labels : ∀ f ∈ fragOccs st c, st.dollarLabels f.js = []
  frames : ∀ v ∈ fragVisits st c, ∀ fr, v.env.head? = some fr → Ctx.frameDuplicates fr = []
  head : (heads st c).length ≤ 1
  nodes : ∀ v ∈ fragVisits st c, ∀ n ∈ v.nodes, Allowed st c v n

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {c : Component} (q : Tagged syn st c)
include q

/-- An allowed element has no attribute, or only `this`. -/
theorem Tagged.items {v : FragVisit} (hv : v ∈ fragVisits st c) {e : Element}
    (he : .element e ∈ v.nodes) :
    e.attributes = [] ∨ ∃ a, (e.form = .special .element ∨ e.form = .special .component) ∧
      e.attributes = [.attribute a] ∧ a.name = "this" := by
  cases q.nodes v hv _ he with
  | element h =>
    cases h with
    | regular _ h => exact .inl h
    | component _ h => exact .inl h
    | svelteComponent hf h hn => exact .inr ⟨_, .inr hf, h, hn⟩
    | self _ h => exact .inl h
    | dynamic hf h hn => exact .inr ⟨_, .inl hf, h, hn⟩
    | boundary _ h => exact .inl h
    | head _ h => exact .inl h

theorem Tagged.binds {v : FragVisit} (hv : v ∈ fragVisits st c) (e : Element)
    (he : .element e ∈ v.nodes) (d : Directive) (hd : .directive d ∈ e.attributes) :
    d.kind ≠ .bind := by
  rcases q.items hv he with h | ⟨a, _, h, _⟩ <;> rw [h] at hd <;> simp at hd

theorem Tagged.renders (v : FragVisit) (hv : v ∈ fragVisits st c) (t) :
    Node.renderTag t ∉ v.nodes := fun h => by cases q.nodes v hv _ h

theorem Tagged.attributes (v : FragVisit) (hv : v ∈ fragVisits st c) (e : Element)
    (he : .element e ∈ v.nodes) : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = [] := by
  rcases q.items hv he with h | ⟨a, _, h, hn⟩ <;> rw [h]
  · rfl
  · simp [Ctx.attrKey, hn, Ctx.laterDuplicates, Ctx.laterDups]

theorem inst_nil : (mkCtx syn st o c).instItems = [] := by
  simp [Ctx.instItems, mkCtx, instanceScript, q.scripts, itemsOf]
theorem mod_nil : (mkCtx syn st o c).modItems = [] := by
  simp [Ctx.modItems, mkCtx, moduleScript, q.scripts, itemsOf]
theorem module_nil : (moduleFrame c).bindings = [] := by
  simp [moduleFrame, moduleScript, instanceScript, q.scripts, itemsOf]
theorem declared_nil : declaredInstanceBindings c = [] := by
  simp [declaredInstanceBindings, instanceScript, q.scripts, itemsOf]
theorem instance_nil : (instanceFrame st c).bindings = [] := by
  simp [instanceFrame, declared_nil q, implicitBindings, instanceScript, q.scripts, itemsOf,
    implicitBindings.go]

theorem dollar_false {r : RefOcc} (hr : r ∈ refOccs syn st c) : r.isDollar = false := by
  simp [RefOcc.isDollar, (q.names r hr).1]

theorem stores_nil : (mkCtx syn st o c).storeNames = [] := by
  unfold Ctx.storeNames
  rw [filter_nil]
  · rfl
  · intro r hr
    simp [RefOcc.isStoreSub, dollar_false q hr]

theorem class_nil : (mkCtx syn st o c).classRefs = [] := by
  change classRefOccs syn st c = []
  unfold classRefOccs
  refine flatMap_nil fun f hf => ?_
  dsimp only
  rw [filter_nil]
  · rfl
  · intro i hi
    have hj : (if (f.place == .moduleScript) = true then
        { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f).js = f.js := by
      split <;> rfl
    rw [hj] at hi
    rw [q.classes f hf i hi, Bool.false_and]

theorem duplicates_nil : (mkCtx syn st o c).checkDuplicates = [] := by
  unfold Ctx.checkDuplicates
  dsimp only
  rw [inst_nil o q, mod_nil o q]
  have h1 : (mkCtx syn st o c).visits.flatMap (fun v =>
      (v.env.head?.elim [] Ctx.frameDuplicates).map
        (fun b => diag .declaration_duplicate b.span)) = [] := by
    refine flatMap_nil fun v hv => ?_
    cases h : v.env.head? with
    | none => rfl
    | some fr => simp only [Option.elim, q.frames v hv fr h, List.map_nil]
  have h2 : ∀ l : List Binding, l.filterMap (fun b =>
      if (instanceFrame (mkCtx syn st o c).st (mkCtx syn st o c).c).bindings.any (·.name == b.name) then
        some (diag .declaration_duplicate b.span) else none) = [] :=
    fun l => filterMap_nil fun b _ => by
      rw [show (instanceFrame (mkCtx syn st o c).st (mkCtx syn st o c).c).bindings = [] from
        instance_nil q]; rfl
  have h3 : (mkCtx syn st o c).frags.flatMap (fun f =>
      (Ctx.scopeDuplicates (mkCtx syn st o c).st.declScope
        (((mkCtx syn st o c).syn.declarations f.js).filter
          (fun b => b.depth > 0 && b.form != .var_))).map
        (fun b => diag .declaration_duplicate b.span)) = [] := by
    refine flatMap_nil fun f hf => ?_
    exact congrArg (List.map _) (q.once f hf)
  rw [h1, h2, h3]
  rfl

theorem dollarNames_nil : (mkCtx syn st o c).checkDollarNames = [] := by
  unfold Ctx.checkDollarNames
  refine flatMap_nil fun f hf => ?_
  refine filterMap_nil fun b hb => ?_
  dsimp only
  rw [checkDeclaredName_plain _ _ (q.declared f hf b hb)]
  exact ite_self none

theorem globals_nil : (mkCtx syn st o c).checkGlobalRefs = [] := by
  unfold Ctx.checkGlobalRefs
  refine filterMap_nil fun r hr => ite_eq_right ?_
  have h := (q.names r hr).1
  have h1 : r.name ≠ "$" := starts_of _ _ (by decide +kernel) h
  simp [h1, starts_dd _ h]

theorem arguments_nil : (mkCtx syn st o c).checkArguments = [] := by
  unfold Ctx.checkArguments
  refine filterMap_nil fun r hr => ite_eq_right ?_
  simp [(q.names r hr).2]

theorem checkStores_nil : (mkCtx syn st o c).checkStores = [] := by
  unfold Ctx.checkStores; rw [stores_nil o q]; rfl

theorem dollarSnippets_nil : (mkCtx syn st o c).checkDollarSnippets = [] := by
  unfold Ctx.checkDollarSnippets; dsimp only; rw [stores_nil o q]
  exact filterMap_nil fun b _ => by simp

theorem importsExports_nil : (mkCtx syn st o c).checkImportsExports = [] := by
  unfold Ctx.checkImportsExports; dsimp only
  rw [inst_nil o q, mod_nil o q]; simp

/-- The only rule about the mode that applies is decl.legacy. -/
theorem checkMode_mem {D : Diagnostic} (h : D ∈ (mkCtx syn st o c).checkMode) :
    (mkCtx syn st o c).runes = false ∧ isUnmarked syn st o c = false ∧
      D.code = .declaration_tag_no_legacy_mode := by
  unfold Ctx.checkMode at h
  rw [inst_nil o q] at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
      have hn := (q.names r hr).1
      have h1 : r.name ≠ "$$props" := starts_of _ _ (by decide +kernel) hn
      have h2 : r.name ≠ "$$restProps" := starts_of _ _ (by decide +kernel) hn
      simp [h1, h2] at h
    · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      obtain ⟨f, _, h⟩ := List.mem_filterMap.mp h
      split at h
      · cases h; exact ⟨by simpa using h1, Bool.eq_false_iff.mpr h2, rfl⟩
      · cases h

theorem binds_nil : (mkCtx syn st o c).binds = [] := by
  unfold Ctx.binds
  refine flatMap_nil fun v hv => flatMap_nil fun n hn => ?_
  split
  · rename_i e
    refine filterMap_nil fun i hi => ?_
    split
    · rename_i d
      exact ite_eq_right fun h => q.binds hv e hn d hi ((kind_beq _ _).mp h)
    · rfl
  · rfl

theorem checkBinds_nil : (mkCtx syn st o c).checkBinds = [] := by
  unfold Ctx.checkBinds; rw [binds_nil o q]; rfl

theorem checkAwait_nil : (mkCtx syn st o c).checkAwait = [] := by
  unfold Ctx.checkAwait; dsimp only
  rw [binds_nil o q, inst_nil o q]
  have h : (mkCtx syn st o c).frags.filter (fun f => f.place == .template && f.role != .pattern &&
      (mkCtx syn st o c).syn.topLevelAwait f.js) = [] :=
    filter_nil fun f hf => by
      have := q.await f hf
      simp only [mkCtx, this, Bool.and_false]
  rw [h]
  simp

theorem checkRunes_nil : (mkCtx syn st o c).checkRunes = [] := by
  unfold Ctx.checkRunes; dsimp only
  have h : (mkCtx syn st o c).runeRefs = [] := by
    unfold Ctx.runeRefs
    split
    · exact filter_nil fun r hr => by simp [RefOcc.isRune, base_rune _ (q.names r hr).1]
    · rfl
  rw [h]
  simp only [List.flatMap_nil, List.nil_append]
  refine flatMap_nil fun v hv => flatMap_nil fun n hn => ?_
  split
  · cases q.nodes v hv _ hn with
    | each _ _ h =>
      split
      · rename_i p hp
        split
        · rename_i i hi
          have := h p hp i (by rw [show (mkCtx syn st o c).st = st from rfl] at hi; rw [hi]; simp)
          have h1 : i.name ≠ "$state" := starts_of _ _ (by decide +kernel) this
          have h2 : i.name ≠ "$derived" := starts_of _ _ (by decide +kernel) this
          simp [h1, h2]
        · rfl
      · rfl
  · rfl

theorem checkProps_nil : (mkCtx syn st o c).checkProps = [] := by
  unfold Ctx.checkProps; dsimp only
  rw [inst_nil o q]
  simp

theorem assignments_nil : (mkCtx syn st o c).checkAssignments = [] := by
  unfold Ctx.checkAssignments
  refine filterMap_nil fun r hr => ?_
  split
  · rename_i h
    have : r.binding = none := q.assigned r hr (by intro e; rw [e] at h; cases h)
    rw [this]; rfl
  · rfl

theorem scriptWarnings_nil : (mkCtx syn st o c).checkScriptWarnings = [] := by
  simp [Ctx.checkScriptWarnings, mkCtx, moduleScript, q.scripts, q.options]

theorem nonReactive_nil : (mkCtx syn st o c).checkNonReactive = [] := by
  unfold Ctx.checkNonReactive; dsimp only
  rw [mod_nil o q, show (instanceFrame (mkCtx syn st o c).st (mkCtx syn st o c).c).bindings = [] from
    instance_nil q]
  simp

theorem checkLegacy_nil : (mkCtx syn st o c).checkLegacy = [] := by
  unfold Ctx.checkLegacy; dsimp only
  have hr : ∀ f : Node → Option Span, (∀ n, (∀ t, n ≠ .renderTag t) → f n = none) →
      (mkCtx syn st o c).visits.flatMap (fun v => v.nodes.filterMap f) = [] :=
    fun f hf => flatMap_nil fun v hv => filterMap_nil fun n hn =>
      hf n fun t e => q.renders v hv t (e ▸ hn)
  have hs : (mkCtx syn st o c).reactiveStatements = [] := by
    unfold Ctx.reactiveStatements; rw [inst_nil o q]; rfl
  have hl : (mkCtx syn st o c).frags.flatMap (fun f => (mkCtx syn st o c).st.dollarLabels f.js) = [] :=
    flatMap_nil fun f hf => q.labels f hf
  rw [hr _ (fun n hn => by cases n <;> first | rfl | exact absurd rfl (hn _)), hs, hl,
    mod_nil o q, inst_nil o q]
  simp

theorem attributes_nil : (mkCtx syn st o c).checkAttributeDuplicates = [] := by
  unfold Ctx.checkAttributeDuplicates; dsimp only
  have h : ((mkCtx syn st o c).visits.flatMap (fun v => v.nodes.filterMap (fun
      | .element e => some e | _ => none)) ++ (mkCtx syn st o c).c.options).flatMap
      (fun e => Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey)) = [] := by
    refine flatMap_nil fun e he => ?_
    rw [show (mkCtx syn st o c).c.options = [] from q.options, List.append_nil] at he
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    obtain ⟨n, hn, he⟩ := List.mem_filterMap.mp he
    cases n <;> cases he
    exact q.attributes v hv _ hn
  exact List.append_eq_nil_iff.mpr ⟨congrArg (List.map _) h, by simp [mkCtx, q.scripts, q.styles]⟩

/-- Every diagnostic of `check` on such a component is that of decl.legacy or is reported by the rules
    of a fragment of the template or of the whole template. -/
theorem tagged_template {D : Diagnostic} (h : D ∈ check syn st o c) :
    ((mkCtx syn st o c).runes = false ∧ isUnmarked syn st o c = false ∧
      D.code = .declaration_tag_no_legacy_mode) ∨
    (∃ v ∈ fragVisits st c, D ∈ (mkCtx syn st o c).fragmentDiags v) ∨
      D ∈ (mkCtx syn st o c).checkComponentWide := by
  unfold check at h
  dsimp only at h
  have h := (List.mem_filter.mp h).1
  have hc : (mkCtx syn st o c).checkClassNames = [] := by
    unfold Ctx.checkClassNames; rw [class_nil o q]; rfl
  have ho : (mkCtx syn st o c).checkOptionsElement = [] := by
    simp [Ctx.checkOptionsElement, mkCtx, q.options]
  rw [hc, List.append_nil] at h
  unfold Ctx.base at h
  rw [duplicates_nil o q, dollarNames_nil o q, globals_nil o q, arguments_nil o q,
    checkStores_nil o q, dollarSnippets_nil o q, importsExports_nil o q,
    checkAwait_nil o q, checkRunes_nil o q, checkProps_nil o q,
    assignments_nil o q, scriptWarnings_nil o q, nonReactive_nil o q, checkLegacy_nil o q,
    attributes_nil o q, ho, checkBinds_nil o q] at h
  simp only [List.nil_append, List.append_nil, Ctx.checkTemplate, List.mem_append,
    List.mem_flatMap] at h
  rcases h with h | h | h
  · exact .inl (checkMode_mem o q h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)
end

end SvelteStatic.Pkg10TemplateTags05
