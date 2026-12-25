/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: acceptance of transition and animate
  directives by the whole of `check` (transition.syntax, animate.syntax).

  `Quiet` lists what a component without scripts must satisfy so that no rule outside the elements
  of its template can report an error: conditions on its expressions and names, none on its
  transition and animate directives. `motion_check` applies it to a component whose template is one
  element, at the top level or in a keyed each block: the errors of `check` are the early errors
  of sec-transition-directive-early-errors and sec-animate-directive-early-errors (`Reported`).
  The structure follows Pkg91AnnexBLegacy01Accept.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg13Transitions02Strip
import SvelteStatic.Pkg91AnnexBLegacy01Forms

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore Pkg15Components02
open Pkg13Transitions01 (IsMotion IsTransition Reported NotSingleChunk Has Twice invalidValue_iff)
open Pkg91AnnexBLegacy01 (PlainName starts_of starts_dd base_rune flatMap_nil filterMap_nil filter_nil
  kind_beq ThisAttr form_eq form_title form_slot
  attrFrags_js NoEvents)

/-- The conditions on a component under which only the rules of its elements can report an error:
    it has no scripts, styles or `<svelte:options>`; its references have plain names and are not
    assignments to a binding; its expressions declare no name with `$` and none twice, have no
    `await` outside functions, no class name with `$` and no label `$`; it has no `bind:`
    directive, declaration tag or render tag, and the name of the item of an each block does not
    start with `$`; no scope and no start tag declares a name twice. -/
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
  contexts : ∀ v ∈ fragVisits st c, ∀ b, Node.eachBlock b ∈ v.nodes → ∀ ctx, b.context = some ctx →
    ∀ i ∈ st.boundNames ctx, i.name.startsWith "$" = false
  attributes : ∀ v ∈ fragVisits st c, ∀ e, Node.element e ∈ v.nodes →
    Ctx.laterDuplicates (e.attributes.filterMap Ctx.attrKey) = []

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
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
  · rename_i b
    split
    · rename_i ctx hc
      split
      · rename_i i hi
        have h : i.name.startsWith "$" = false :=
          q.contexts v hv b hn ctx hc i (by
            rw [show st.boundNames ctx = _ from hi]; exact List.mem_singleton.mpr rfl)
        have h1 : i.name ≠ "$state" := starts_of _ _ (by decide +kernel) h
        have h2 : i.name ≠ "$derived" := starts_of _ _ (by decide +kernel) h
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

/-- **The errors of a quiet component are those of its template**: every diagnostic of `check` on
    it is reported by the rules of a fragment of the template or of the whole template; the
    clauses transition.syntax and animate.syntax are about the first. -/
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


end SvelteStatic.Pkg13Transitions02
