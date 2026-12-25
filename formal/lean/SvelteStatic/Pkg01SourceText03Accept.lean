/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: exports that no rule may reject, in the check
  that the executable runs (source.export.reexport-not-local, source.export.instance-reexport,
  source.export.instance-var). `Pkg01SourceText03Strip.lean` relates the groups of `check`; this
  file adds the rules of the extended model and the unified check.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03Strip

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Pkg01SourceText01 SvelteStatic.Pkg01SourceText02

variable (v : Bool)

theorem withRef_memberRoot (x : Ctx) (r : RefOcc) (e : Js) :
    (x.withRef r).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot]
    rw [show (x.withRef r).syn = x.syn from rfl]
    split
    · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

/-- A binding is reassigned or not whatever additional reference that only reads there is
    (source.export.state-reassigned, scope.dollar.class-expression). -/
theorem withRef_reassigned (x : Ctx) {r : RefOcc} (hw : r.ref.role = .read) (b : Binding) :
    (x.withRef r).reassigned b = x.reassigned b := by
  have ht : ∀ d, (x.withRef r).bindTarget d = x.bindTarget d := by
    intro d
    unfold Ctx.bindTarget
    simp only [withRef_memberRoot]
    rfl
  unfold Ctx.reassigned
  simp only [ht]
  simp only [show (x.withRef r).refs = x.refs ++ [r] from rfl, List.any_append, List.any_cons,
    List.any_nil, hw, show (RefRole.read == RefRole.assign) = false from rfl,
    show (RefRole.read == RefRole.update) = false from rfl, Bool.or_false, Bool.false_and]
  rfl

theorem classRefs_read {syn : JsSyntax} {st : JsStatic} {c : Component} {r : RefOcc}
    (h : r ∈ classRefOccs syn st c) : r.ref.role = .read := by
  unfold classRefOccs at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨f, _, i, _, rfl⟩ := h
  rfl

/-- `VarOk` does not depend on the additional reference for the name of a class expression when the
    mode stays the same and the reference does not write (scope.dollar.class-expression). -/
theorem varOk_withRef {x : Ctx} {r : RefOcc} (h : VarOk v x)
    (hr : v = true → (x.withRef r).runes = x.runes) (hw : r.ref.role = .read) :
    VarOk v (x.withRef r) := by
  intro hv b hb hf
  have hb' := h hv b hb hf
  unfold Barred IsDerived IsState at hb' ⊢
  rw [hr hv, withRef_reassigned x hw]
  exact hb'

theorem check_strip (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h7 : VarOk v (mkCtx syn st o c)) (hv : v = false ∨ determineMode syn st o c = .runes) :
    check syn st o (strip v c) = check syn st o c := by
  have hr : v = false ∨ (mkCtx syn st o c).runes = true := by
    rcases hv with h | h
    · exact .inl h
    · right; unfold Ctx.runes mkCtx; rw [h]; rfl
  unfold check
  simp only
  rw [strip_mkCtx, strip_base v _ h7 hr]
  have h1 : (stripCtx v (mkCtx syn st o c)).checkClassNames = (mkCtx syn st o c).checkClassNames := by
    unfold Ctx.checkClassNames
    rw [show (stripCtx v (mkCtx syn st o c)).classRefs = (mkCtx syn st o c).classRefs.map (mapRef v)
      from rfl, List.flatMap_map]
    unfold List.flatMap
    refine congrArg List.flatten (List.map_congr_left (fun r hrm => ?_))
    have hw : r.ref.role = .read := classRefs_read hrm
    rw [strip_withRef, strip_base v]
    · rfl
    · refine varOk_withRef v h7 (fun hv' => ?_) hw
      rcases hv with h | h
      · rw [h] at hv'; cases hv'
      · rw [withRef_runes h r]
        rcases hr with h2 | h2
        · rw [h2] at hv'; cases hv'
        · exact h2.symm
    · rcases hv with h | h
      · exact .inl h
      · exact .inr (withRef_runes h r)
  rw [h1]
  congr 1
  funext e
  unfold Ctx.suppressed
  rw [strip_ignores]

section Extended
variable (y : XCtx)

/-- `stripCtx` in the context of the extended model (source.export.instance-reexport). -/
def stripX (y : XCtx) : XCtx := { y with x := stripCtx v y.x }

theorem e1 : (stripX v y).checkCompileOptions = y.checkCompileOptions := by rfl
theorem e2 : (stripX v y).checkOptionsAttributes = y.checkOptionsAttributes := by rfl
theorem e3 : (stripX v y).checkCustomElementProps = y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps
  rw [show (stripX v y).x.instItems = y.x.instItems.map (stripItem v) from strip_inst v y.x,
    flatMap_strip v _ (by strips)]
  simp only [stripX, stripCtx, strip_scopeEnv, rune_env]
  rfl
theorem e4 : (stripX v y).checkStructure = y.checkStructure := by
  have h : ∀ p : Script → Bool, (∀ s, p (stripScript v s) = p s) →
      ((strip v y.x.c).scripts.filter p) = (y.x.c.scripts.filter p).map (stripScript v) := by
    intro p hp
    unfold strip
    simp only [List.filter_map]
    congr 2
    funext s
    exact hp s
  unfold XCtx.checkStructure
  simp only [show (stripX v y).x.c = strip v y.x.c from rfl]
  rw [scripts_flat v y.x.c (fun as => as.flatMap _), h _ (fun _ => rfl), h _ (fun _ => rfl)]
  simp only [← List.map_drop, ← List.map_append, List.map_map]
  rfl
theorem e5 : (stripX v y).checkPlacement = y.checkPlacement := by
  unfold XCtx.checkPlacement
  rw [show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  rfl
theorem e6 : (stripX v y).checkAutoClosed = y.checkAutoClosed := by
  unfold XCtx.checkAutoClosed
  rfl
theorem e7 : (stripX v y).checkElements = y.checkElements := by
  have h : ∀ w ign e, (stripX v y).elementDiags (mapVisit v w) ign e = y.elementDiags w ign e := by
    intro w ign e
    unfold XCtx.elementDiags
    simp only [show (mapVisit v w).env = mapEnv v w.env from rfl, resolve_map,
      show (stripX v y).x.refs = y.x.refs.map (mapRef v) from rfl, List.any_map, Function.comp_def,
      ref_binding]
    refine app2 (app2 rfl ?_) rfl
    split
    · cases resolve w.env e.name with
      | none => rfl
      | some b =>
        simp only [Option.map_some]
        have hb : ∀ r : RefOcc, ((r.binding.map (unexport v)).any (sameBinding (unexport v b))) =
            r.binding.any (sameBinding b) := by
          intro r; rw [any_unexport v _ _ (fun _ => rfl)]; rfl
        simp only [hb]
        rfl
    · rfl
  unfold XCtx.checkElements
  rw [show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  simp only [h]
  rfl
theorem e8 : (stripX v y).checkBindings = y.checkBindings := by
  unfold XCtx.checkBindings
  have h : ∀ b, (stripX v y).x.bindTarget b = y.x.bindTarget b := strip_bindTarget v y.x
  rw [show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  simp only [h, show ∀ w, (mapVisit v w).env = mapEnv v w.env from fun _ => rfl, resolve_map]
  have ha : ∀ (o : Option Binding) (l : List Span),
      ((o.map (unexport v)).any (fun b => b.form == .eachItem && l.contains b.span)) =
        o.any (fun b => b.form == .eachItem && l.contains b.span) :=
    fun o l => any_unexport v o _ (fun _ => rfl)
  have hrs : (stripX v y).restIdentSpans = y.restIdentSpans := by
    unfold XCtx.restIdentSpans
    rw [show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map]
    rfl
  simp only [ha, hrs]
  rfl
theorem strip_parens (e : Js) : (stripX v y).stripParens e = y.stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens]
    have : (stripX v y).x.syn = y.x.syn := rfl
    rw [this]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl
theorem e9 : (stripX v y).checkTags = y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags
  simp only [strip_parens]
  rw [show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  rfl
theorem e10 : (stripX v y).checkCustomRenderer = y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer
  rw [show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  rfl
theorem e11 : (stripX v y).checkRuneUsage = y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage
  simp only [stripX, stripCtx, strip_storeSubscription, List.filterMap_map, Function.comp_def,
    ref_binding, Option.isNone_map]
  rfl
theorem e12 : (stripX v y).checkTypeScript = y.checkTypeScript := by
  unfold XCtx.checkTypeScript
  rw [show (stripX v y).x.frags = y.x.frags.map (mapFrag v) from rfl, List.flatMap_map]
  rfl
theorem e13 : (stripX v y).checkBidi = y.checkBidi := by
  unfold XCtx.checkBidi
  have h : ∀ sp, (stripX v y).x.scriptIgnoreCodes sp = y.x.scriptIgnoreCodes sp :=
    strip_ignores v y.x
  simp only [h]
  rw [show (stripX v y).x.frags = y.x.frags.map (mapFrag v) from rfl,
    show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map,
    List.flatMap_map, List.filter_map, List.flatMap_map]
  refine app2 rfl ?_
  refine congrArg (List.flatMap · _) (funext fun w => ?_)
  refine congrArg (List.flatMap · _) (funext fun p => ?_)
  rw [show (mapVisit v w).env = mapEnv v w.env from rfl,
    show (mapVisit v w).ancestors = w.ancestors from rfl]
  refine Eq.trans (congrArg _ (nodeFrags_env v y.x.st w.env w.ancestors p.1)) ?_
  rw [List.flatMap_map]
  rfl
theorem e14 : (stripX v y).checkIgnoreWords = y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords
  have h1 : ∀ s, scriptIgnoreComment (strip v y.x.c) (stripScript v s) = scriptIgnoreComment y.x.c s :=
    fun _ => rfl
  simp only [show (stripX v y).x.c = strip v y.x.c from rfl,
    show (strip v y.x.c).scripts = y.x.c.scripts.map (stripScript v) from rfl,
    show (stripX v y).x.frags = y.x.frags.map (mapFrag v) from rfl,
    show (stripX v y).x.visits = y.x.visits.map (mapVisit v) from rfl, List.flatMap_map, h1]
  rfl

theorem strip_rules : (stripX v y).rules = y.rules := by
  unfold XCtx.rules
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  rfl

end Extended

theorem checkAll_strip (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component)
    (h7 : VarOk v (mkCtx syn st (CheckOptions.ofCompile co) c))
    (hv : v = false ∨ determineMode syn st (CheckOptions.ofCompile co) c = .runes) :
    checkAll syn st jc co filtered (strip v c) = checkAll syn st jc co filtered c := by
  unfold checkAll
  simp only
  rw [check_strip v _ _ _ _ h7 hv, strip_mkCtx]
  have h : (⟨stripCtx v (mkCtx syn st (CheckOptions.ofCompile co) c), jc, co⟩ : XCtx) =
      stripX v ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ := rfl
  rw [h, strip_rules]
  simp only [strip_ignores]
  rfl

/-! ## The unified check -/

section Full
open SvelteStatic.Unified SvelteStatic.Es SvelteStatic.Rows

theorem any_forms {p q : Binding → Bool} : ∀ {l : List Binding}, (∀ b ∈ l, p b = q b) →
    l.any p = l.any q
  | [], _ => rfl
  | b :: l, h => by
    rw [List.any_cons, List.any_cons, h b List.mem_cons_self,
      any_forms (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem strip_reassignedIn (x : Ctx) (p : Es.Place) (A : List Item) :
    reassignedIn (stripCtx v x) p A = reassignedIn x p A := by
  funext e
  unfold reassignedIn
  rw [strip_inst, flatMap_strip v _ (by strips)]
  simp only [show (stripCtx v x).c = strip v x.c from rfl, show (stripCtx v x).st = x.st from rfl,
    strip_moduleFrame, strip_instanceFrame]
  refine congrArg (_ || ·) ?_
  split
  · rfl
  · rw [← apply_ite (mapFrame v)]
    simp only [mapFrame, List.find?_map]
    rw [Option.any_map]
    simp only [Function.comp_def, strip_reassigned]
    rfl

theorem strip_declTag (x : Ctx) (l : List Item) :
    declTagDiags (stripCtx v x) l = declTagDiags x l := by
  unfold declTagDiags
  rw [show (stripCtx v x).runes = x.runes from rfl]
  split
  · rfl
  dsimp only
  rw [show (stripCtx v x).visits = x.visits.map (mapVisit v) from rfl, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun w => ?_)
  have he : (((mapVisit v w).env.headD ⟨.template, []⟩).bindings) =
      ((w.env.headD ⟨.template, []⟩).bindings).map (unexport v) := by
    simp only [mapVisit, mapEnv]
    cases w.env <;> rfl
  rw [he, List.filter_map, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun b => ?_)
  rw [show (unexport v b).span = b.span from rfl]
  simp only [strip_reassigned]
  split
  · rfl
  · split
    · rfl
    · rw [show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.filterMap_map]
      refine congrArg (List.filterMap · _) (funext fun r => ?_)
      have hb : ((mapRef v r).binding.any (sameBinding (unexport v b))) =
          r.binding.any (sameBinding b) := by
        rw [ref_binding, any_unexport v _ _ (fun _ => rfl)]; rfl
      simp only [Function.comp, hb]
      rfl

theorem strip_componentDiags (x : Ctx) (gs : List PlacedGroup) :
    componentDiags (stripCtx v x) gs = componentDiags x gs := by
  unfold componentDiags
  simp only [strip_reassignedIn, strip_declTag]
  rfl

theorem strip_creation (x : Ctx) (side : SideTable) (gs : List PlacedGroup) :
    componentCreationSpans (stripCtx v x) side gs = componentCreationSpans x side gs := by
  have h : ∀ b, isDefaultSvelteBinding (strip v x.c) b = isDefaultSvelteBinding x.c b := by
    intro b
    unfold isDefaultSvelteBinding
    rw [strip_module, strip_instance, strip_itemsOf, strip_itemsOf, ← List.map_append,
      any_strip v _ (by strips)]
  have h3 : ∀ isp, calleeIsComponent (stripCtx v x) isp = calleeIsComponent x isp := by
    intro isp
    unfold calleeIsComponent
    rw [show (stripCtx v x).c = strip v x.c from rfl,
      show (stripCtx v x).refs = x.refs.map (mapRef v) from rfl, List.any_map]
    simp only [show isDefaultSvelteBinding (strip v x.c) = isDefaultSvelteBinding x.c from
      funext h, Function.comp_def, ref_binding]
    refine congrArg (List.any _ ·) (funext fun r => ?_)
    rw [any_unexport v _ _ (fun _ => rfl)]
    rfl
  unfold componentCreationSpans
  refine congrArg (List.filterMap · _) (funext fun e => ?_)
  unfold compCreationOf
  simp only [h3]

theorem contentDecls_form {st : JsStatic} {ns : List Node} {b : Binding}
    (h : b ∈ contentDecls st ns) : b.form ≠ .var_ := by
  unfold contentDecls at h
  obtain ⟨n, _, hb⟩ := List.mem_flatMap.mp h
  cases n with
  | constTag t =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (show b ∈ List.map _ _ from hb)
    intro h; cases h
  | declarationTag t =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (show b ∈ List.map _ _ from hb)
    show declTagForm t ≠ .var_
    unfold declTagForm
    split <;> (intro h; cases h)
  | _ => simp [isDeclTag] at hb

theorem contains_unexport {l : List Binding} (h : ∀ b ∈ l, b.form ≠ .var_) (b : Binding) :
    l.contains (unexport v b) = l.contains b := by
  by_cases hv : (v && b.form == .var_) = true
  · have hf : b.form = .var_ := by simp at hv; exact hv.2
    have h1 : l.contains b = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      exact fun hb => h b hb hf
    have h2 : l.contains (unexport v b) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      exact fun hb => h _ hb hf
    rw [h1, h2]
  · have : unexport v b = b := by
      unfold unexport
      rw [Bool.not_eq_true] at hv
      rw [hv]
      simp
    rw [this]

theorem strip_constRef (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    constRefSpans syn st o (strip v c) = constRefSpans syn st o c := by
  unfold constRefSpans
  split
  · rw [strip_visits, strip_refs, List.flatMap_map]
    refine congrArg (List.flatMap · _) (funext fun w => ?_)
    unfold visitConstRefs
    rw [show (mapVisit v w).kind = w.kind from rfl, show (mapVisit v w).nodes = w.nodes from rfl]
    split
    · refine congrArg (List.flatMap · _) (funext fun s => ?_)
      rw [List.filter_map, List.map_map]
      refine congrArg (List.map _) (congrArg (List.filter · _) (funext fun r => ?_))
      simp only [Function.comp, ref_binding]
      cases r.binding with
      | none => rfl
      | some b =>
        simp only [Option.map_some, contains_unexport v (fun _ => contentDecls_form)]
        rfl
    · rfl
  · rfl

/-- **The exports that no rule may reject** (source.export.reexport-not-local,
    source.export.instance-reexport; with `v`, source.export.instance-var): the check that the
    executable runs gives the same diagnostics for a component and for the component without its
    re-exports, and in runes mode without the `export` of its `var` declarations. -/
theorem full_strip (u : UInput) (c : Component) (h7 : VarOk v (u.ctx c))
    (hv : v = false ∨ (u.ctx c).mode = .runes) :
    checkUnifiedFull u (strip v c) = checkUnifiedFull u c := by
  have hx : u.ctx (strip v c) = stripCtx v (u.ctx c) :=
    strip_mkCtx v c (uSt u.groups u.syntax u.static) _ _
  have h1 := checkAll_strip v (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
    u.compileOptions u.filtered c h7 hv
  have h2 := strip_constRef v (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
    (CheckOptions.ofCompile u.compileOptions) c
  have h3 : SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer (strip v c) =
      SvelteStatic.A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer c := by
    unfold SvelteStatic.A11y.a11yCheck
    rw [strip_mode]
    rfl
  have hk : keepW (stripCtx v (u.ctx c)) u.filtered = keepW (u.ctx c) u.filtered := by
    funext e
    unfold keepW
    rw [strip_ignores]
  have ht : tagInvalidSpans u.side.uni (stripCtx v (u.ctx c)) = tagInvalidSpans u.side.uni (u.ctx c) := by
    unfold tagInvalidSpans templateElements
    rw [show (stripCtx v (u.ctx c)).visits = (u.ctx c).visits.map (mapVisit v) from rfl,
      List.flatMap_map]
    rfl
  unfold checkUnifiedFull checkUnified
  rw [hx, ht]
  dsimp only
  rw [h1, h2, h3]
  change _ ++ ((componentDiags (u.ctx (strip v c)) _).map _ ++
    (componentCreationSpans (u.ctx (strip v c)) _ _).map _).filter
      (keepW (u.ctx (strip v c)) _) ++ _ ++ _ ++ _ = _
  rw [hx, strip_componentDiags, strip_creation, hk]
  rfl

end Full

end SvelteStatic.Pkg01SourceText03
