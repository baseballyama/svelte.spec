/-
  Annex D.3 (SvelteStatic), package 16-special-elements-02: the components in which only the rules
  of the elements and of the binding expressions can report something.

  `Calm` is the condition `Quiet` of package 91-annex-b-legacy-01 without its restriction that the
  template has no `bind:` directive (svelte-window.directives-allowed and
  svelte-element.bind-this-ok are about them). `calm_template` proves that every diagnostic of
  `check` on such a component comes from the rules of the fragments of the template, of the whole
  template, or of the binding expressions. The proofs of the lemmas for the other groups of rules
  are those of `Quiet`, which did not use the restriction, except `checkAwait_nil`.
-/
import SvelteStatic.Pkg91AnnexBLegacy01Accept

namespace SvelteStatic.Pkg16SpecialElements02

open SvelteCore
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainName kind_beq starts_of starts_dd base_rune flatMap_nil
  filterMap_nil filter_nil)

/-- The `bind:` directive has no function binding with an arrow function whose body has an `await`
    (bind.early.await, async.enable.illegal-directive). -/
def NoArrowAwait (syn : JsSyntax) (st : JsStatic) (d : Directive) : Prop :=
  ∀ ex ops, d.value.bind (·.singleExpression?) = some ex →
    syn.shape (eraseTs syn ex) = .sequence ops →
    ∀ op ∈ ops, ¬ st.arrowBodyAwait
      (Ctx.arrowOperand ⟨syn, st, {}, default, .runes, [], [], [], []⟩ op) = true

/-- The conditions on a component under which only the rules of its elements and of its binding
    expressions can report an error: it has no scripts, styles or `<svelte:options>`; its references
    have plain names and are not assignments to a binding; its expressions declare no name with `$`
    and none twice, have no `await` outside functions, no class name with `$` and no label `$`; it
    has no block with a context, declaration tag or render tag; no scope and no start tag declares
    a name twice (sec-scopes, sec-runes, sec-mode-early-errors, attr.duplicate). -/
structure Calm (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop where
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
  arrows : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes →
    ∀ d, AttrItem.directive d ∈ e.attributes → d.kind = .bind → NoArrowAwait syn st d
  frames : ∀ v ∈ fragVisits st c, ∀ fr, v.env.head? = some fr → Ctx.frameDuplicates fr = []
  root : ∀ b ∈ fragDecls st .template c.fragment, b.form = .constTag
  roles : ∀ f ∈ fragOccs st c, f.role ≠ .declaration
  renders : ∀ v ∈ fragVisits st c, ∀ t, Node.renderTag t ∉ v.nodes
  contexts : ∀ v ∈ fragVisits st c, ∀ b, Node.eachBlock b ∉ v.nodes
  attributes : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes →
    Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []

section
variable {syn : JsSyntax} {st : JsStatic} (o : CheckOptions) {c : Component} (q : Calm syn st c)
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

theorem checkAwait_nil : (mkCtx syn st o c).checkAwait = [] := by
  unfold Ctx.checkAwait; dsimp only
  rw [inst_nil o q]
  have h : (mkCtx syn st o c).frags.filter (fun f => f.place == .template && f.role != .pattern &&
      (mkCtx syn st o c).syn.topLevelAwait f.js) = [] :=
    filter_nil fun f hf => by
      have := q.await f hf
      simp only [mkCtx, this, Bool.and_false]
  rw [h]
  generalize hb : (mkCtx syn st o c).binds.filterMap _ = l
  have hl : l = [] := by
    rw [← hb]
    refine filterMap_nil fun b hbm => ?_
    unfold Ctx.binds at hbm
    obtain ⟨v, hv, hbm⟩ := List.mem_flatMap.mp hbm
    obtain ⟨n, hn, hbm⟩ := List.mem_flatMap.mp hbm
    cases n with
    | element e =>
      obtain ⟨i, hi, hbm⟩ := List.mem_filterMap.mp hbm
      cases i with
      | directive d =>
        dsimp only at hbm
        split at hbm
        · rename_i hk
          cases hbm
          have hq := q.arrows v hv e hn d hi ((kind_beq _ _).mp hk)
          dsimp only
          cases hs : d.value.bind (·.singleExpression?) with
          | none => rfl
          | some ex =>
            simp only [Option.bind_some]
            split
            · rename_i ops hops
              rw [ite_eq_right]
              intro ha
              obtain ⟨op, hop, ha⟩ := List.any_eq_true.mp ha
              exact hq ex ops hs hops op hop ha
            · rfl
        · cases hbm
      | _ => cases hbm
    | _ => cases hbm
  subst hl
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

/-- **The errors of a calm component are those of its template and of its bindings**: every
    diagnostic of `check` on it is reported by the rules of a fragment of the template, of the whole
    template, or of the binding expressions (sec-bind-directive-early-errors); and the errors of the
    last are errors of `check`. -/
theorem calm_template {D : Diagnostic} (h : D ∈ check syn st o c) :
    (∃ v ∈ fragVisits st c, D ∈ (mkCtx syn st o c).fragmentDiags v) ∨
      D ∈ (mkCtx syn st o c).checkComponentWide ∨ D ∈ (mkCtx syn st o c).checkBinds := by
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
    checkAwait_nil o q, checkRunes_nil o q, checkProps_nil o q,
    assignments_nil o q, scriptWarnings_nil o q, nonReactive_nil o q, checkLegacy_nil o q,
    attributes_nil o q, ho] at h
  simp only [List.nil_append, List.append_nil, Ctx.checkTemplate, List.mem_append,
    List.mem_flatMap] at h
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)
end

end SvelteStatic.Pkg16SpecialElements02
