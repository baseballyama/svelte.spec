/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-01: acceptance of `on:` and `let:`
  directives by the whole of `check` (legacy.on.syntax, legacy.let.syntax, legacy.let.runes-mode).

  `Quiet` lists what a component without scripts must satisfy so that no rule outside the elements
  of its template can report an error: conditions on its expressions and names, none on its `on:`
  and `let:` directives. `quiet_errors` proves that every error of `check` on such a component is
  an error of an element (or of the rules of the whole template). `on_check` and `let_check` apply
  it to a component whose template is one element with an `on:` or `let:` directive among its
  attributes: the errors of `check` are the errors of the directive (`OnError`, `LetError`).
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg91AnnexBLegacy01Frame

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore Pkg15Components02

/-- A name that no rule for references reserves: it does not start with `$`
    (sec-classifydollarreferences, scope.dollar.global-reference) and is not `arguments`
    (scope.arguments). -/
def PlainName (n : String) : Prop := n.startsWith "$" = false ∧ n ≠ "arguments"

/-- The conditions on a component under which only the rules of its elements can report an error:
    it has no scripts, styles or `<svelte:options>`; its references have plain names and are not
    assignments to a binding; its expressions declare no name with `$` and none twice, have no
    `await` outside functions, no class name with `$` and no label `$`; it has no `bind:`
    directive, block with a context, declaration tag or render tag; no scope and no start tag
    declares a name twice. -/
structure Quiet (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop where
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
  binds : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes →
    ∀ d, AttrItem.directive d ∈ e.attributes → d.kind ≠ .bind
  frames : ∀ v ∈ fragVisits st c, ∀ fr, v.env.head? = some fr → Ctx.frameDuplicates fr = []
  root : ∀ b ∈ fragDecls st .template c.fragment, b.form = .constTag
  roles : ∀ f ∈ fragOccs st c, f.role ≠ .declaration
  renders : ∀ v ∈ fragVisits st c, ∀ t, Node.renderTag t ∉ v.nodes
  contexts : ∀ v ∈ fragVisits st c, ∀ b, Node.eachBlock b ∉ v.nodes
  attributes : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes →
    Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

theorem starts_of (n p : String) (h : p.startsWith "$" = true) (hn : n.startsWith "$" = false) :
    n ≠ p := by rintro rfl; rw [h] at hn; cases hn

theorem starts_dd (n : String) (h : n.startsWith "$" = false) : n.startsWith "$$" = false := by
  rw [← Bool.not_eq_true] at h ⊢
  intro h2
  apply h
  rw [String.startsWith_string_iff] at h2 ⊢
  refine List.IsPrefix.trans ?_ h2
  exact ⟨['$'], by decide⟩

theorem base_rune (n : String) (h : n.startsWith "$" = false) : isBaseRuneName n = false := by
  rw [← Bool.not_eq_true]
  intro h2
  unfold isBaseRuneName Rune.baseNames at h2
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> (subst h2; revert h; decide +kernel)

theorem flatMap_nil {α β : Type} {l : List α} {f : α → List β} (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := List.flatMap_eq_nil_iff.mpr h
theorem filterMap_nil {α β : Type} {l : List α} {f : α → Option β} (h : ∀ a ∈ l, f a = none) :
    l.filterMap f = [] := List.filterMap_eq_nil_iff.mpr h
theorem filter_nil {α : Type} {l : List α} {f : α → Bool} (h : ∀ a ∈ l, f a = false) :
    l.filter f = [] := List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha]

variable (o) (q : Quiet syn st c)
include q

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

theorem binds_nil : (mkCtx syn st o c).binds = [] := by
  unfold Ctx.binds
  refine flatMap_nil fun v hv => flatMap_nil fun n hn => ?_
  split
  · rename_i e
    refine filterMap_nil fun i hi => ?_
    split
    · rename_i d
      exact ite_eq_right fun h => q.binds v hv e hn d hi ((kind_beq _ _).mp h)
    · rfl
  · rfl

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
  have h2 : ((fragDecls (mkCtx syn st o c).st .template (mkCtx syn st o c).c.fragment).filter
      (fun b => b.form == .snippet || b.form == .declLet || b.form == .declConst)) = [] :=
    filter_nil fun b hb => by rw [q.root b hb]; rfl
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

theorem checkMode_nil : (mkCtx syn st o c).checkMode = [] := by
  unfold Ctx.checkMode
  rw [inst_nil o q]
  split
  · rw [List.append_eq_nil_iff]
    refine ⟨filterMap_nil fun r hr => ?_, rfl⟩
    have h := (q.names r hr).1
    have h1 : r.name ≠ "$$props" := starts_of _ _ (by decide +kernel) h
    have h2 : r.name ≠ "$$restProps" := starts_of _ _ (by decide +kernel) h
    simp [h1, h2]
  · split
    · rfl
    · refine filterMap_nil fun f hf => ite_eq_right fun h => ?_
      have := q.roles f hf
      revert h this
      cases f.role <;> intro h h' <;> first | (cases h; done) | exact h' rfl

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
  · exact absurd hn (q.contexts v hv _)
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

/-- **The errors of a quiet component are those of its template**: every diagnostic of `check` on
    it is reported by the rules of a fragment of the template or of the whole template; the
    clauses legacy.on.syntax and legacy.let.syntax are about the first. -/
theorem quiet_template {D : Diagnostic} (h : D ∈ check syn st o c) :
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
    checkStores_nil o q, dollarSnippets_nil o q, importsExports_nil o q, checkMode_nil o q,
    checkBinds_nil o q, checkAwait_nil o q, checkRunes_nil o q, checkProps_nil o q,
    assignments_nil o q, scriptWarnings_nil o q, nonReactive_nil o q, checkLegacy_nil o q,
    attributes_nil o q, ho] at h
  simp only [List.nil_append, List.append_nil, Ctx.checkTemplate, List.mem_append,
    List.mem_flatMap] at h
  exact h
end

/-! ## Components whose template is one element -/

/-- An expression that no rule outside the element rejects: its references have plain names, it
    declares no name with `$` and none twice, and it has no `await` outside functions, no class
    name with `$` and no label `$` (chapters 03, 04 and 08). -/
structure PlainExpr (syn : JsSyntax) (st : JsStatic) (f : Js) : Prop where
  names : ∀ r ∈ syn.references f, PlainName r.name
  declared : ∀ b ∈ syn.declarations f, b.name.startsWith "$" = false
  once : Ctx.scopeDuplicates st.declScope
    ((syn.declarations f).filter (fun b => b.depth > 0 && b.form != .var_)) = []
  await : syn.topLevelAwait f = false
  classes : ∀ i ∈ st.classNames f, i.name.startsWith "$" = false
  labels : st.dollarLabels f = []

/-- An element without content whose start tag has only attributes and `on:` and `let:`
    directives, with plain expressions, distinct attribute names and distinct names of the `let:`
    directives. Nothing is assumed about the names, modifiers and values of the `on:` directives,
    and about the values of the `let:` directives only that they do not declare a name twice. -/
structure PlainElement (syn : JsSyntax) (st : JsStatic) (e : Element) : Prop where
  children : e.children = []
  items : ∀ i ∈ e.attributes, (∃ a, i = .attribute a) ∨
    ∃ d, i = .directive d ∧ (d.kind = .on ∨ d.kind = .let_)
  exprs : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js
  name : e.form = .component → PlainName (firstSegment e.name)
  lets : Ctx.frameDuplicates (contentFrame st e.form e.attributes []) = []
  attrs : Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []

/-- Where the element stands: at the top level of the component, or in an `{#if test}` block
    (legacy.svelte-self.early.placement accepts `svelte:self` only in a block, a snippet or a
    component). -/
inductive Site where
  | top
  | inIf (test : Js) (body block : Span)

/-- The template with the element `e` at the site. -/
def Site.fragment : Site → Element → List Node
  | .top, e => [.element e]
  | .inIf t b s, e => [.ifBlock ⟨[⟨t, [.element e], b⟩], none, s⟩]

/-- The component without scripts, styles and `<svelte:options>` whose template is the element `e`
    at the site (sec-component-structure). -/
def Site.component (p : Site) (src : String) (ts : Bool) (e : Element) : Component :=
  { source := src, ts, scripts := [], styles := [], options := [], fragment := p.fragment e }

/-- The ancestors of the element at the site. -/
def Site.ancestors : Site → List Anc
  | .top => []
  | .inIf _ _ _ => [.block .if_]

/-- The kind of the fragment of the element at the site. -/
def Site.kind : Site → FragKind
  | .top => .root
  | .inIf _ _ _ => .ifBranch

/-- The test of the block of the site is a plain expression, and no white space follows the `{` of
    the block (if.opening-whitespace). -/
def Site.Plain (syn : JsSyntax) (st : JsStatic) (src : String) : Site → Prop
  | .top => True
  | .inIf t b _ => PlainExpr syn st t ∧ (charAt src (b.start + 1)).any isJsWhitespace = false

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

/-- What a fragment of the component is: the fragment of the element, the content of the element,
    or the root fragment with the block. -/
inductive SiteVisit (st : JsStatic) (p : Site) (e : Element) : FragVisit → Prop where
  | element {v : FragVisit} : v.kind = p.kind → v.nodes = [.element e] →
      v.ancestors = p.ancestors → (∀ n, resolve v.env n = none) →
      (∀ fr, v.env.head? = some fr → fr.bindings = []) → SiteVisit st p e v
  | content {v : FragVisit} : v.nodes = [] →
      (∀ fr, v.env.head? = some fr → fr = contentFrame st e.form e.attributes []) →
      v.kind = .children e.form e.name (hasSlotAttr e.attributes) → SiteVisit st p e v
  | block {v : FragVisit} {t : Js} {b s : Span} : p = .inIf t b s → v.kind = .root →
      v.nodes = [.ifBlock ⟨[⟨t, [.element e], b⟩], none, s⟩] → (∀ n, resolve v.env n = none) →
      (∀ fr, v.env.head? = some fr → fr.bindings = []) → v.ancestors = [] → SiteVisit st p e v

theorem site_visit (hch : e.children = []) {v : FragVisit}
    (hv : v ∈ fragVisits st (p.component src ts e)) : SiteVisit st p e v := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  cases hch
  cases p with
  | top =>
    have : fragVisits st (Site.top.component src ts ⟨form, name, nsp, attrs, [], ending, sp⟩) =
        [_, _] := rfl
    rw [this] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .element rfl rfl rfl (fun _ => rfl) (fun fr h => by cases h; rfl)
    · cases List.mem_singleton.mp hv
      exact .content rfl (fun fr h => by cases h; rfl) rfl
  | inIf t b s =>
    have : fragVisits st ((Site.inIf t b s).component src ts
        ⟨form, name, nsp, attrs, [], ending, sp⟩) = [_, _, _] := rfl
    rw [this] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .block rfl rfl rfl (fun _ => rfl) (fun fr h => by cases h; rfl) rfl
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact .element rfl rfl rfl (fun _ => rfl) (fun fr h => by cases h; rfl)
      · cases List.mem_singleton.mp hv
        exact .content rfl (fun fr h => by cases h; rfl) rfl

/-- The fragments of an item do not depend on the scope and the ancestors. -/
theorem attrFrags_js {env : Env} {anc : List Anc} {i : AttrItem} {f : FragOcc}
    (h : f ∈ attrFrags env anc i) : (∃ g ∈ attrFrags [] [] i, g.js = f.js) ∧ f.env = env ∧
      f.role ≠ .declaration := by
  cases i with
  | «attribute» a =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl, by intro h; cases h⟩
  | spread a s => cases List.mem_singleton.mp h; exact ⟨⟨_, List.mem_singleton.mpr rfl, rfl⟩, rfl, by intro h; cases h⟩
  | attach a s => cases List.mem_singleton.mp h; exact ⟨⟨_, List.mem_singleton.mpr rfl, rfl⟩, rfl, by intro h; cases h⟩
  | directive d =>
    unfold attrFrags at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      rw [ite_eq_right hk]
      exact ⟨⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl, by intro h; cases h⟩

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
    rcases he.items i hi with ⟨a, rfl⟩ | ⟨d, rfl, _⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
      intro h; cases h
    · unfold attrFrags at hf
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
        rcases he.items i hi with ⟨a, rfl⟩ | ⟨d, rfl, hk | hk⟩
        · cases hr
        · simp only [hk] at hr; cases hr
        · simp only [hk] at hr; cases hr

/-- A component whose template is one plain element is quiet. -/
theorem site_quiet (he : PlainElement syn st e) (hp : p.Plain syn st src) :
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
      rcases he.items _ hd with ⟨a, h⟩ | ⟨d', h, hk⟩
      · cases h
      · cases h; rcases hk with hk | hk <;> rw [hk] <;> intro h <;> cases h
  frames v hv fr hfr := by
    cases site_visit he.children hv with
    | content _ h => rw [h fr hfr]; exact he.lets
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
    | element _ h => rw [h] at hn; cases List.mem_singleton.mp hn; exact he.attrs

end

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

/-- Whether an attribute is an event attribute (`onclick={h}`): such an attribute next to an `on:`
    directive is the error of event.early.mixed, of another clause. -/
def NoEvents (items : List AttrItem) : Prop :=
  ∀ a, AttrItem.attribute a ∈ items → Ctx.isEventAttribute a = false

/-- The rules of the whole template report nothing for one element without event attributes. -/
theorem site_wide (hch : e.children = []) (hev : NoEvents e.attributes)
    (hopt : e.form ≠ .options) :
    (mkCtx syn st o (p.component src ts e)).checkComponentWide = [] := by
  have hel : ∀ f : Node → Option Element, (f (.element e) = some e) →
      (∀ b, f (.ifBlock b) = none) →
      (mkCtx syn st o (p.component src ts e)).visits.flatMap (fun v => v.nodes.filterMap f) = [e] := by
    intro f h1 h2
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    cases hch
    cases p with
    | top =>
      change ([[.element _], []] : List (List Node)).flatMap (fun l => l.filterMap f) = _
      simp [h1]
    | inIf t b s =>
      change ([[.ifBlock _], [.element _], []] : List (List Node)).flatMap (fun l => l.filterMap f) = _
      simp [h1, h2]
  have hdrop : ∀ q : Element → Bool, ([e].filter q).drop 1 = [] := by
    intro q; cases h : q e <;> simp [h]
  unfold Ctx.checkComponentWide
  dsimp only
  rw [hel _ rfl (fun _ => rfl)]
  have ho : (mkCtx syn st o (p.component src ts e)).c.options = [] := rfl
  have hany : ∀ f : AttrItem → Bool, (∀ a, f (.attribute a) = Ctx.isEventAttribute a) →
      (∀ i, (∀ a, i ≠ .attribute a) → f i = false) →
      ([e].filter Ctx.isRegularLike).any (fun e => e.attributes.any f) = false := by
    intro f h1 h2
    rw [List.any_eq_false]
    intro e' he'
    cases List.mem_singleton.mp (List.mem_filter.mp he').1
    rw [Bool.not_eq_true, List.any_eq_false]
    intro i hi
    rw [Bool.not_eq_true]
    cases i with
    | «attribute» a => rw [h1]; exact hev a hi
    | _ => exact h2 _ (by intro a h; cases h)
  rw [hany _ (fun _ => rfl) (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))]
  simp only [ho, hdrop, List.nil_append, List.map_nil, List.filterMap_nil]
  rfl

/-- Every diagnostic of `check` on a component whose template is one plain element is reported by
    the rules of that element. -/
theorem site_diag (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hev : NoEvents e.attributes) (hopt : e.form ≠ .options) {D : Diagnostic}
    (h : D ∈ check syn st o (p.component src ts e)) :
    ∃ v ign, v.kind = p.kind ∧ v.ancestors = p.ancestors ∧
      D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v ign e := by
  have hel : ∀ v : FragVisit, v.nodes = [.element e] → (v.kind.isClause = true → v.kind = .ifBranch) →
      (D ∈ (mkCtx syn st o (p.component src ts e)).fragmentDiags v ↔
        D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v
          (Ctx.nodeIgnores (mkCtx syn st o (p.component src ts e)) v 0) e) := by
    intro v hv _
    unfold Ctx.fragmentDiags
    dsimp only
    rw [hv]
    cases v.kind.isClause <;> simp [List.zipIdx]
  rcases quiet_template o (site_quiet he hp) h with ⟨v, hv, h⟩ | h
  · cases site_visit he.children hv with
    | element h1 h2 h3 => exact ⟨v, _, h1, h3, (hel v h2 (by rw [h1]; cases p <;> simp [Site.kind, FragKind.isClause])).mp h⟩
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

/-- Every error of the rules of the element at its site is an error of `check`. -/
theorem site_error (hch : e.children = []) {D : Diagnostic} (hs : D.severity = .error)
    {v : FragVisit} (hv : v ∈ fragVisits st (p.component src ts e)) (hk : v.kind = p.kind)
    (h : D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v
      (Ctx.nodeIgnores (mkCtx syn st o (p.component src ts e)) v 0) e) :
    D ∈ check syn st o (p.component src ts e) := by
  have hel : ∀ v : FragVisit, v.nodes = [.element e] → (v.kind.isClause = true → v.kind = .ifBranch) →
      (D ∈ (mkCtx syn st o (p.component src ts e)).fragmentDiags v ↔
        D ∈ (mkCtx syn st o (p.component src ts e)).elementDiags v
          (Ctx.nodeIgnores (mkCtx syn st o (p.component src ts e)) v 0) e) := by
    intro v hv _
    unfold Ctx.fragmentDiags
    dsimp only
    rw [hv]
    cases v.kind.isClause <;> simp [List.zipIdx]
  have hf : D ∈ (mkCtx syn st o (p.component src ts e)).fragmentDiags v := by
    cases site_visit hch hv with
    | element h1 h2 h3 => exact (hel v h2 (by rw [h1]; cases p <;> simp [Site.kind, FragKind.isClause])).mpr h
    | content _ _ h3 => rw [h3] at hk; cases p <;> cases hk
    | block h1 h2 => subst h1; rw [h2] at hk; cases hk
  have hb : D ∈ (mkCtx syn st o (p.component src ts e)).base := by
    have : D ∈ (mkCtx syn st o (p.component src ts e)).checkTemplate :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hf⟩)
    simp only [Ctx.base, List.mem_append, this, true_or, or_true]
  unfold check
  exact List.mem_filter.mpr ⟨List.mem_append_left _ hb, by simp [suppressed_error _ D hs]⟩

/-- The rules of the element `e` at the site report no error, whatever the mode, the scopes and
    the ignored codes are: the element is accepted by the clauses about its other attributes. -/
def Accepted (p : Site) (e : Element) : Prop :=
  ∀ (x : Ctx) (v : FragVisit) (ign : List String), v.kind = p.kind → v.ancestors = p.ancestors →
    ∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error

variable {l r : List AttrItem} {d : Directive}

theorem visit_exists (hch : e.children = []) : ∃ v ∈ fragVisits st (p.component src ts e),
    v.kind = p.kind ∧ v.ancestors = p.ancestors := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  cases hch
  cases p with
  | top => exact ⟨_, List.mem_cons_self, rfl, rfl⟩
  | inIf t b s => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩

/-- **legacy.on.syntax**: on a component whose template is an element that accepts `on:`
    directives (`OnElement`: a regular element, `svelte:element`, `svelte:window`,
    `svelte:document`, `svelte:body`, a component, `svelte:component` or `svelte:self`), with an
    `on:` directive `d` at any place among attributes that are accepted without it, the errors of
    `check` are the early errors of the directive (`OnError`) and nothing else. This holds in both
    modes, for every name, modifiers and value of `d`. -/
theorem on_check (hk : d.kind = .on)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : OnElement p.ancestors e) (hb : Accepted p (withItems e (l ++ r)))
    (hev : NoEvents (l ++ r)) {D : Diagnostic} (hs : D.severity = .error) :
    D ∈ check syn st o (p.component src ts (withItems e (l ++ .directive d :: r))) ↔ OnError e d D := by
  have hev' : NoEvents (withItems e (l ++ .directive d :: r)).attributes := fun a ha => hev a (by
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_append_right _ h)
  have hopt : (withItems e (l ++ .directive d :: r)).form ≠ .options := by
    change e.form ≠ .options
    rcases hf with ⟨h | h, _⟩ | (h | h | h) | (h | h | h) <;> simp [h]
  constructor
  · intro h
    obtain ⟨v, ign, h1, h2, h⟩ := site_diag syn st o he hp hev' hopt h
    rcases (on_adds _ v ign e l r d hk (h2 ▸ hf) D).mp h with h | h | ⟨_, _, _, rfl⟩
    · exact absurd hs (hb _ v ign h1 h2 D h)
    · exact h
    · cases hs
  · intro h
    obtain ⟨v, hv, h1, h2⟩ := visit_exists (st := st) (p := p) (src := src) (ts := ts) he.children
    exact site_error syn st o he.children hs hv h1
      ((on_adds _ v _ e l r d hk (h2 ▸ hf) D).mpr (.inr (.inl h)))

/-- **legacy.let.syntax**: the statement of `on_check` for a `let:` directive on a component, a
    regular element, a slot element, `svelte:element`, `svelte:component`, `svelte:self` or
    `svelte:fragment` (`LetElement`): the errors of `check` are those of the directive
    (`LetError`) and nothing else, in both modes. -/
theorem let_check (hk : d.kind = .let_)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : LetElement p.ancestors e) (hb : Accepted p (withItems e (l ++ r)))
    (hev : NoEvents (l ++ r)) {D : Diagnostic} (hs : D.severity = .error) :
    D ∈ check syn st o (p.component src ts (withItems e (l ++ .directive d :: r))) ↔
      LetError e (l ++ r) d D := by
  have hev' : NoEvents (withItems e (l ++ .directive d :: r)).attributes := fun a ha => hev a (by
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_append_right _ h)
  have hopt : (withItems e (l ++ .directive d :: r)).form ≠ .options := by
    change e.form ≠ .options
    rcases hf with ⟨h | h, _⟩ | (h | h | h) | h <;> simp [h]
  constructor
  · intro h
    obtain ⟨v, ign, h1, h2, h⟩ := site_diag syn st o he hp hev' hopt h
    rcases (let_adds _ v ign e l r d hk (h2 ▸ hf) D).mp h with h | h
    · exact absurd hs (hb _ v ign h1 h2 D h)
    · exact h
  · intro h
    obtain ⟨v, hv, h1, h2⟩ := visit_exists (st := st) (p := p) (src := src) (ts := ts) he.children
    exact site_error syn st o he.children hs hv h1
      ((let_adds _ v _ e l r d hk (h2 ▸ hf) D).mpr (.inr h))

/-- **legacy.on.syntax, acceptance**: the component of `on_check` has no compile error exactly
    when the directive has a name, its value contains no text, its modifiers are allowed on a
    regular element or `svelte:element` and do not conflict there, and are none or `once` on a
    component, `svelte:component` or `svelte:self`. -/
theorem on_accepted (hk : d.kind = .on)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : OnElement p.ancestors e) (hb : Accepted p (withItems e (l ++ r)))
    (hev : NoEvents (l ++ r)) :
    errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      d.name ≠ "" ∧ (∀ v, d.value = some v → ¬ ContainsText v) ∧
        (RegularLike e → ¬ UnknownModifier d.modifiers ∧ ¬ PassiveConflict d.modifiers) ∧
        (ComponentLike e → d.modifiers = [] ∨ d.modifiers = ["once"]) := by
  have key : errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      ∀ D, ¬ OnError e d D := by
    unfold errors
    rw [List.filter_eq_nil_iff]
    constructor
    · intro h D hD
      exact h D ((on_check syn st o hk he hp hf hb hev hD.severity).mpr hD) (by simp [hD.severity])
    · intro h D hD hs
      have hs := by simpa using hs
      exact h D ((on_check syn st o hk he hp hf hb hev hs).mp hD)
  rw [key]
  constructor
  · intro h
    refine ⟨fun h1 => h _ (.name h1), fun v h1 h2 => h _ (.value h1 h2),
      fun h1 => ⟨fun h2 => h _ (.modifier h1 h2), fun h2 => h _ (.passive h1 h2)⟩, fun h1 => ?_⟩
    by_cases h2 : d.modifiers = []
    · exact .inl h2
    · by_cases h3 : d.modifiers = ["once"]
      · exact .inr h3
      · exact absurd (.component h1 h2 h3) (h _)
  · rintro ⟨h1, h2, h3, h4⟩ D hD
    cases hD with
    | name h => exact h1 h
    | value h h' => exact h2 _ h h'
    | modifier h h' => exact (h3 h).1 h'
    | passive h h' => exact (h3 h).2 h'
    | component h h' h'' => exact (h4 h).elim h' h''

/-- **legacy.let.syntax, acceptance** (and legacy.let.runes-mode, "MUST work in runes mode"): the
    component of `let_check` has no compile error, in either mode, exactly when the directive has a
    name and its value contains no text; its content is empty, so that snippet.props.let-conflict
    cannot apply. -/
theorem let_accepted (hk : d.kind = .let_)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : LetElement p.ancestors e) (hb : Accepted p (withItems e (l ++ r)))
    (hev : NoEvents (l ++ r)) :
    errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      d.name ≠ "" ∧ ∀ v, d.value = some v → ¬ ContainsText v := by
  have key : errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      ∀ D, ¬ LetError e (l ++ r) d D := by
    unfold errors
    rw [List.filter_eq_nil_iff]
    constructor
    · intro h D hD
      exact h D ((let_check syn st o hk he hp hf hb hev hD.severity).mpr hD) (by simp [hD.severity])
    · intro h D hD hs
      have hs := by simpa using hs
      exact h D ((let_check syn st o hk he hp hf hb hev hs).mp hD)
  have hch : e.children = [] := he.children
  rw [key]
  constructor
  · intro h
    exact ⟨fun h1 => h _ (.name h1), fun v h1 h2 => h _ (.value h1 h2)⟩
  · rintro ⟨h1, h2⟩ D hD
    cases hD with
    | name h => exact h1 h
    | value h h' => exact h2 _ h h'
    | snippet _ _ h => obtain ⟨b, hb, _⟩ := h; rw [hch] at hb; cases hb

/-- **legacy.let.runes-mode, "without a warning"**: in the component of `let_check`, in either
    mode, every warning of `check` is one that the rules give to the element without the
    directive. -/
theorem let_no_warning (hk : d.kind = .let_)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : LetElement p.ancestors e) (hev : NoEvents (l ++ r)) {D : Diagnostic}
    (hs : D.severity = .warning)
    (h : D ∈ check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) :
    ∃ (v : FragVisit) (ign : List String), v.kind = p.kind ∧ v.ancestors = p.ancestors ∧
      D ∈ (mkCtx syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))).elementDiags
        v ign (withItems e (l ++ r)) := by
  have hev' : NoEvents (withItems e (l ++ .directive d :: r)).attributes := fun a ha => hev a (by
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_append_right _ h)
  have hopt : (withItems e (l ++ .directive d :: r)).form ≠ .options := by
    change e.form ≠ .options
    rcases hf with ⟨h | h, _⟩ | (h | h | h) | h <;> simp [h]
  obtain ⟨v, ign, h1, h2, h⟩ := site_diag syn st o he hp hev' hopt h
  rcases (let_adds _ v ign e l r d hk (h2 ▸ hf) D).mp h with h | h
  · exact ⟨v, ign, h1, h2, h⟩
  · rw [h.severity] at hs; cases hs
end
end SvelteStatic.Pkg91AnnexBLegacy01
