/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: which rules of `check` can report
  `block_unexpected_character` (if.opening-whitespace, each.opening-whitespace,
  key.opening-whitespace, await.opening-whitespace), `each_key_without_as` (each.key-without-as)
  and `block_empty` (block.empty).

  `watched` marks these codes. `Clean l` says that no diagnostic of `l` has one of them. Every
  group of rules of `Ctx.base` other than the rules of the nodes of the template
  (`Ctx.fragmentDiags`) is clean, so that the theorems of `Pkg09ControlFlow04.lean` hold in both
  directions for `checkUnifiedFull` as a whole and not only for one rule. The method is that of
  `Pkg01SourceText02Clean.lean`.
-/
import SvelteStatic.RuleTheorems
import SvelteStatic.UnifiedFull

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore

/-- The codes of the opening-whitespace requirements, of each.key-without-as and of block.empty. -/
def watched : Code → Bool
  | .block_unexpected_character | .each_key_without_as | .block_empty => true
  | _ => false

/-- No diagnostic of `l` has a watched code. -/
def Clean (l : List Diagnostic) : Prop := ∀ d ∈ l, watched d.code = false

/-- An optional diagnostic does not have a watched code. -/
def CleanO (o : Option Diagnostic) : Prop := ∀ d, o = some d → watched d.code = false

theorem clean_nil : Clean [] := fun _ h => by cases h

theorem clean_cons {d : Diagnostic} {l : List Diagnostic} (h : watched d.code = false)
    (hl : Clean l) : Clean (d :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hl e he

theorem clean_append {l l' : List Diagnostic} (h : Clean l) (h' : Clean l') : Clean (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem clean_flatMap {α : Type} {l : List α} {f : α → List Diagnostic}
    (h : ∀ a, Clean (f a)) : Clean (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem clean_map {α : Type} {l : List α} {f : α → Diagnostic}
    (h : ∀ a, watched (f a).code = false) : Clean (l.map f) := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  exact h a

theorem clean_filterMap {α : Type} {l : List α} {f : α → Option Diagnostic}
    (h : ∀ a, CleanO (f a)) : Clean (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem clean_warn {ign : List String} {code : Code} {sp : Span} (h : watched code = false) :
    Clean (Ctx.warn ign code sp) := by
  unfold Ctx.warn
  split
  · exact clean_nil
  · exact clean_cons h clean_nil

theorem cleanO_none : CleanO none := fun _ h => by cases h

theorem cleanO_some {d : Diagnostic} (h : watched d.code = false) : CleanO (some d) := by
  intro e he; cases he; exact h

/-- A code computed by a function that never gives a watched code. -/
def CleanC (o : Option Code) : Prop := ∀ c, o = some c → watched c = false

theorem cleanO_map {o : Option Code} {sp : Span} (h : CleanC o) :
    CleanO (o.map (fun c => diag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c => cases hd; exact h c rfl

theorem clean_toList_map {o : Option Code} {sp : Span} (h : CleanC o) :
    Clean (o.toList.map (fun c => diag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c =>
    simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hd
    subst hd; exact h c rfl

theorem cleanC_none : CleanC none := fun _ h => by cases h
theorem cleanC_some {c : Code} (h : watched c = false) : CleanC (some c) := by
  intro e he; cases he; exact h

theorem cleanO_bind {α : Type} {o : Option α} {f : α → Option Diagnostic}
    (h : ∀ a, CleanO (f a)) : CleanO (o.bind f) := by
  intro d hd
  cases o with
  | none => cases hd
  | some a => exact h a d hd

/-- Decides `Clean` by the structure of the list: every diagnostic in it is written with its code. -/
syntax "tagclean" : tactic
macro_rules
  | `(tactic| tagclean) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact clean_nil
      | with_reducible exact cleanO_none
      | with_reducible exact cleanC_none
      | with_reducible exact clean_warn rfl
      | with_reducible exact cleanO_some rfl
      | with_reducible exact cleanC_some rfl
      | with_reducible exact clean_map (fun _ => rfl)
      | with_reducible refine clean_append ?_ ?_
      | with_reducible refine clean_cons rfl ?_
      | with_reducible refine clean_flatMap (fun _ => ?_)
      | with_reducible refine clean_filterMap (fun _ => ?_)
      | with_reducible refine clean_toList_map ?_
      | with_reducible refine cleanO_map ?_
      | with_reducible refine cleanO_bind (fun _ => ?_)
      | split
      | dsimp only))

variable (x : Ctx)

/-! ## The groups of rules other than the template -/

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; tagclean

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; tagclean

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; tagclean
  all_goals exact h _ _

theorem clean_checkGlobalRefs : Clean x.checkGlobalRefs := by unfold Ctx.checkGlobalRefs; tagclean
theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; tagclean
theorem clean_storeDiags (n : String) : Clean (x.storeDiags n) := by unfold Ctx.storeDiags; tagclean

theorem clean_checkStores : Clean x.checkStores := by
  unfold Ctx.checkStores; exact clean_flatMap (clean_storeDiags x)

theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; tagclean

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; tagclean

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> tagclean

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; tagclean
  all_goals exact h _ _

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; tagclean

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; tagclean

theorem cleanC_placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    CleanC (x.placementCode f r p) := by unfold Ctx.placementCode; tagclean

theorem clean_callDiags (r : RefOcc) (s : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) : Clean (x.callDiags r s n sp aw rest) := by
  have h := cleanC_placementCode x
  unfold Ctx.callDiags; tagclean
  all_goals exact h _ _ _

theorem clean_walk (r : RefOcc) (s : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Clean (Ctx.runeDiags.walk x r s sp n steps)
  | [], n => by unfold Ctx.runeDiags.walk; tagclean
  | .computed :: _, n => by unfold Ctx.runeDiags.walk; tagclean
  | .callee .. :: _, n => by unfold Ctx.runeDiags.walk; exact clean_callDiags x _ _ _ _ _ _
  | .member p :: rest, n => by
    have ih := clean_walk r s sp rest
    unfold Ctx.runeDiags.walk
    tagclean
    all_goals exact ih _

theorem clean_checkRunes : Clean x.checkRunes := by
  have h : ∀ r, Clean (x.runeDiags r) := fun r => clean_walk x _ _ _ _ _
  unfold Ctx.checkRunes; tagclean
  all_goals exact h _

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by tagclean)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> tagclean

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; tagclean
  all_goals exact h _ _

theorem clean_checkScriptWarnings : Clean x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings; tagclean

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; tagclean

theorem clean_checkLegacy : Clean x.checkLegacy := by unfold Ctx.checkLegacy; tagclean

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; tagclean

theorem clean_checkOptionsElement : Clean x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement; tagclean

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; tagclean

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; tagclean

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; tagclean
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; tagclean
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; tagclean
  all_goals exact h _ _

theorem clean_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.elementDiags v ign e) := by
  have h1 := clean_directiveDiags e
  have h2 := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags; tagclean

/-! ## The extended rules -/

/-- No diagnostic of the extended model in `l` has a watched code. -/
def CleanX (l : List XDiagnostic) : Prop := ∀ d ∈ l, ∀ c, d.code = .base c → watched c = false

/-- An optional diagnostic of the extended model does not have a watched code. -/
def CleanXO (o : Option XDiagnostic) : Prop :=
  ∀ d, o = some d → ∀ c, d.code = .base c → watched c = false

theorem cleanX_nil : CleanX [] := fun _ h => by cases h
theorem cleanXO_none : CleanXO none := fun _ h => by cases h

theorem cleanX_cons {c : XCode} {sp : Span} {l : List XDiagnostic} (hl : CleanX l) :
    CleanX (xdiag c sp :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · intro c' h; cases h
  · exact hl e he

theorem cleanXO_some {c : XCode} {sp : Span} : CleanXO (some (xdiag c sp)) := by
  intro d hd c' h; cases hd; cases h

theorem cleanX_append {l l' : List XDiagnostic} (h : CleanX l) (h' : CleanX l') :
    CleanX (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem cleanX_flatMap {α : Type} {l : List α} {f : α → List XDiagnostic}
    (h : ∀ a, CleanX (f a)) : CleanX (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem cleanX_map {α : Type} {l : List α} {f : α → XCode} {g : α → Span} :
    CleanX (l.map (fun a => xdiag (f a) (g a))) := by
  intro d hd c h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  cases h

theorem cleanX_filterMap {α : Type} {l : List α} {f : α → Option XDiagnostic}
    (h : ∀ a, CleanXO (f a)) : CleanX (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem cleanX_warn {ign : List String} {code : XCode} {sp : Span} :
    CleanX (XCtx.warn ign code sp) := by
  unfold XCtx.warn
  split
  · exact cleanX_nil
  · exact cleanX_cons cleanX_nil

theorem cleanX_take {l : List XDiagnostic} (n : Nat) (h : CleanX l) : CleanX (l.take n) :=
  fun d hd => h d (List.mem_of_mem_take hd)

theorem cleanXO_map {o : Option XCode} {sp : Span} : CleanXO (o.map (fun c => xdiag c sp)) := by
  intro d hd c h
  cases o with
  | none => cases hd
  | some c => cases hd; cases h

theorem cleanXO_bind {α : Type} {o : Option α} {f : α → Option XDiagnostic}
    (h : ∀ a, CleanXO (f a)) : CleanXO (o.bind f) := by
  intro d hd
  cases o with
  | none => cases hd
  | some a => exact h a d hd

/-- Decides `CleanX` by the structure of the list. -/
syntax "tagcleanx" : tactic
macro_rules
  | `(tactic| tagcleanx) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact cleanX_nil
      | with_reducible exact cleanXO_none
      | with_reducible exact cleanX_warn
      | with_reducible exact cleanXO_some
      | with_reducible exact cleanX_map
      | with_reducible exact cleanXO_map
      | with_reducible refine cleanX_append ?_ ?_
      | with_reducible refine cleanX_cons ?_
      | with_reducible refine cleanX_flatMap (fun _ => ?_)
      | with_reducible refine cleanX_filterMap (fun _ => ?_)
      | with_reducible refine cleanXO_bind (fun _ => ?_)
      | with_reducible refine cleanX_take _ ?_
      | split
      | dsimp only))

variable (y : XCtx)

theorem cx1 : CleanX y.checkOptionsAttributes := by unfold XCtx.checkOptionsAttributes; tagcleanx
theorem cx2 : CleanX y.checkCustomElementProps := by unfold XCtx.checkCustomElementProps; tagcleanx
theorem cx3 : CleanX y.checkStructure := by unfold XCtx.checkStructure; tagcleanx

theorem cx_placementDiag (ign : List String) (b : Bool) (sp : Span) :
    CleanX (XCtx.placementDiag ign b sp) := by unfold XCtx.placementDiag; tagcleanx
theorem cx_elementPlacement (ign : List String) (anc : List Anc) (c : String) (sp : Span) :
    CleanX (XCtx.elementPlacement ign anc c sp) := by
  have h := cx_placementDiag
  unfold XCtx.elementPlacement; tagcleanx
  all_goals exact h _ _ _
theorem cx_textPlacement (anc : List Anc) (sp : Span) : CleanX (XCtx.textPlacement anc sp) := by
  unfold XCtx.textPlacement; tagcleanx
theorem cx_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    CleanX (y.elementDiags v ign e) := by unfold XCtx.elementDiags; tagcleanx
theorem cx_renderDiags (t : RenderTag) : CleanX (y.renderDiags t) := by
  unfold XCtx.renderDiags; tagcleanx
theorem cx_debugDiags (t : DebugTag) : CleanX (y.debugDiags t) := by
  unfold XCtx.debugDiags; tagcleanx
theorem cx_wordDiags (d : String) (sp : Span) : CleanX (y.wordDiags d sp) := by
  unfold XCtx.wordDiags; tagcleanx
theorem cx_htmlIgnoreDiags (v : FragVisit) : CleanX (y.htmlIgnoreDiags v) := by
  have h := cx_wordDiags y
  unfold XCtx.htmlIgnoreDiags; tagcleanx
  all_goals exact h _ _

theorem cx4 : CleanX y.checkPlacement := by
  have h1 := cx_elementPlacement
  have h2 := cx_textPlacement
  unfold XCtx.checkPlacement; tagcleanx
  all_goals first | exact h1 _ _ _ _ | exact h2 _ _
theorem cx5 : CleanX y.checkAutoClosed := by unfold XCtx.checkAutoClosed; tagcleanx
theorem cx6 : CleanX y.checkElements := by
  unfold XCtx.checkElements; tagcleanx
  all_goals exact cx_elementDiags y _ _ _
theorem cx7 : CleanX y.checkBindings := by unfold XCtx.checkBindings; tagcleanx
theorem cx8 : CleanX y.checkTags := by
  unfold XCtx.checkTags; tagcleanx
  all_goals first | exact cx_renderDiags y _ | exact cx_debugDiags y _
theorem cx9 : CleanX y.checkCustomRenderer := by unfold XCtx.checkCustomRenderer; tagcleanx
theorem cx10 : CleanX y.checkRuneUsage := by unfold XCtx.checkRuneUsage; tagcleanx
theorem cx11 : CleanX y.checkTypeScript := by unfold XCtx.checkTypeScript; tagcleanx
theorem cx12 : CleanX y.checkBidi := by unfold XCtx.checkBidi; tagcleanx
theorem cx13 : CleanX y.checkIgnoreWords := by
  unfold XCtx.checkIgnoreWords; tagcleanx
  all_goals first | exact cx_htmlIgnoreDiags y _ | exact cx_wordDiags y _ _
/-- The warnings of the compile options have no watched code. -/
def CleanA (l : List AnyCode) : Prop := ∀ a ∈ l, ∀ c, a = .base c → watched c = false

theorem validateFlat_ok {rows : List (String × Options.Accept)} {o : OptValue} {ws : List AnyCode}
    (h : Options.validateFlat rows o = .ok ws) : ws = [] := by
  unfold Options.validateFlat at h
  repeat' split at h
  all_goals first | (cases h; rfl; done) | (cases h; done)

theorem checkValue_ok {a : Options.Accept} {v : OptValue} {ws : List AnyCode}
    (h : Options.checkValue a v = .ok ws) : ws = [] := by
  unfold Options.checkValue at h
  repeat' split at h
  all_goals first | (cases h; rfl; done) | (cases h; done) | exact validateFlat_ok h

theorem foldlM_nil {α : Type} {f : List AnyCode → α → Except XCode (List AnyCode)}
    (hf : ∀ acc a r, f acc a = .ok r → r = acc) :
    ∀ (l : List α) (acc r : List AnyCode), l.foldlM f acc = .ok r → r = acc
  | [], acc, r, h => by simp only [List.foldlM_nil, pure, Except.pure] at h; cases h; rfl
  | a :: l, acc, r, h => by
    rw [List.foldlM_cons] at h
    cases hx : f acc a with
    | error e => rw [hx] at h; cases h
    | ok r' =>
      rw [hx] at h
      have := foldlM_nil hf l r' r h
      rw [this, hf acc a r' hx]

theorem cleanA_validate {o : OptValue} {ws : List AnyCode} (h : Options.validate o = .ok ws) :
    CleanA ws := by
  unfold Options.validate at h
  split at h
  · split at h
    · cases h
    · dsimp only at h
      generalize hfold : List.foldlM (m := Except XCode) (_ : List AnyCode → _ → _) _ Options.topRows = q at h
      cases q with
      | error e => cases h
      | ok r =>
        have hr : r = [] := by
          refine foldlM_nil ?_ _ _ _ hfold
          rintro acc ⟨k, a⟩ r' h'
          dsimp only at h'
          generalize hc : Options.checkValue a _ = w at h'
          cases w with
          | error e => cases h'
          | ok w => cases h'; rw [checkValue_ok hc]; simp
        subst hr
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · cases h
          intro a ha c hc
          subst hc
          simp only [List.nil_append, List.mem_append, List.mem_filterMap] at ha
          rcases ha with ⟨x, _, ha⟩ | ha
          · split at ha <;> cases ha
          · unfold Options.otherWarnings at ha
            simp only [List.mem_append] at ha
            rcases ha with (ha | ha) | ha <;> split at ha <;>
              simp only [List.mem_singleton, List.not_mem_nil, AnyCode.base.injEq,
                reduceCtorEq] at ha <;> subst ha <;> rfl
  · cases h

theorem cx14 : CleanX y.checkCompileOptions := by
  have h : ∀ ws, Options.validate y.co = .ok ws →
      CleanX (ws.map (fun c => (⟨c, noSpan⟩ : XDiagnostic))) := by
    intro ws hw d hd c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact cleanA_validate hw a ha c hc
  unfold XCtx.checkCompileOptions; tagcleanx
  all_goals exact h _ (by assumption)

theorem cx_complexDiags (c : CssComplexSelector) (b : Bool) : CleanX (Css.complexDiags c b) := by
  unfold Css.complexDiags; tagcleanx

theorem cx_ruleDiags (a b : Bool) (l : CssSelectorList) (block : List CssNode) (sp : Span) :
    CleanX (Css.ruleDiags a b l block sp) := by
  have h := cx_complexDiags
  unfold Css.ruleDiags; tagcleanx
  all_goals exact h _ _

mutual
theorem cx_nodesDiags (a b : Bool) : ∀ l, CleanX (Css.nodesDiags a b l)
  | [] => by unfold Css.nodesDiags; tagcleanx
  | n :: ns => by
    unfold Css.nodesDiags
    exact cleanX_append (cx_nodeDiags a b n) (cx_nodesDiags a b ns)
theorem cx_nodeDiags (a b : Bool) : ∀ n, CleanX (Css.nodeDiags a b n)
  | .rule ⟨l, block, sp⟩ => by
    unfold Css.nodeDiags
    exact cleanX_append (cx_ruleDiags _ _ _ _ _) (cx_nodesDiags _ _ _)
  | .atRule ⟨_, _, some block, _⟩ => by unfold Css.nodeDiags; exact cx_nodesDiags _ _ _
  | .atRule ⟨_, _, none, _⟩ => by unfold Css.nodeDiags; tagcleanx
  | .declaration _ => by unfold Css.nodeDiags; tagcleanx
end

/-- The rules that the extended model adds to `check` give no watched code. -/
theorem cleanX_rules : CleanX y.rules := by
  unfold XCtx.rules
  iterate 14 refine cleanX_append ?_ ?_
  · exact cx14 y
  · exact cx1 y
  · exact cx2 y
  · exact cx3 y
  · exact cx4 y
  · exact cx5 y
  · exact cx6 y
  · exact cx7 y
  · exact cx8 y
  · exact cx9 y
  · exact cx10 y
  · exact cx11 y
  · exact cx12 y
  · exact cx13 y
  · exact cleanX_flatMap (fun _ => cx_nodesDiags _ _ _)

/-! ## Where a watched code comes from -/

/-- A watched code of the groups of rules (`Ctx.base`) comes from the rules of the nodes of the
    template. -/
theorem mem_base_iff (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ ∃ v ∈ x.visits, d ∈ x.fragmentDiags v := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  rw [← List.mem_flatMap]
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
    · exact (no (clean_checkAwait x) h).elim
    · exact (no (clean_checkRunes x) h).elim
    · exact (no (clean_checkProps x) h).elim
    · exact (no (clean_checkAssignments x) h).elim
    · exact h
    · exact (no (clean_checkComponentWide x) h).elim
    · exact (no (clean_checkScriptWarnings x) h).elim
    · exact (no (clean_checkNonReactive x) h).elim
    · exact (no (clean_checkLegacy x) h).elim
    · exact (no (clean_checkAttributeDuplicates x) h).elim
    · exact (no (clean_checkOptionsElement x) h).elim
  · intro h; simp only [h, true_or, or_true]

/-- A watched error for the name of a class expression comes from the groups of rules, at the span
    of the name (scope.dollar.class-expression). -/
theorem mem_checkClassNames (d : Diagnostic) (hw : watched d.code = true)
    (h : d ∈ x.checkClassNames) :
    d.severity = .error ∧ ∃ r ∈ x.classRefs, d.span = r.ref.span := by
  unfold Ctx.checkClassNames at h
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
  unfold Ctx.classNameDiags at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h; cases hw
  · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.2.1, r, hr, h.2.2⟩

/-- A watched error of `check`, at a span that is not that of the name of a class expression, comes
    from the nodes of the template. -/
theorem mem_check_error (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) (hs : d.severity = .error)
    (hn : ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ d.span) :
    d ∈ check syn st o c ↔ ∃ v ∈ fragVisits st c, d ∈ (mkCtx syn st o c).fragmentDiags v := by
  have hb := mem_base_iff (mkCtx syn st o c) d hw
  have hv : (mkCtx syn st o c).visits = fragVisits st c := rfl
  rw [hv] at hb
  rw [← hb]
  unfold check
  simp only [List.mem_filter, List.mem_append]
  constructor
  · rintro ⟨h | h, _⟩
    · exact h
    · obtain ⟨_, r, hr, hs⟩ := mem_checkClassNames _ _ hw h
      exact absurd hs.symm (hn r hr)
  · intro h
    refine ⟨.inl h, ?_⟩
    unfold Ctx.suppressed
    rw [hs]; rfl

/-- `block_empty` of `check` comes from the nodes of the template, and a comment of JavaScript does
    not suppress it. -/
theorem mem_check_empty (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (s : Span) :
    diag .block_empty s ∈ check syn st o c ↔
      (∃ v ∈ fragVisits st c, diag .block_empty s ∈ (mkCtx syn st o c).fragmentDiags v) ∧
        Code.block_empty.name ∉ (mkCtx syn st o c).scriptIgnoreCodes s := by
  have hb := mem_base_iff (mkCtx syn st o c) (diag .block_empty s) rfl
  have hv : (mkCtx syn st o c).visits = fragVisits st c := rfl
  rw [hv] at hb
  rw [← hb]
  have hsup : (!(mkCtx syn st o c).suppressed (diag .block_empty s)) = true ↔
      Code.block_empty.name ∉ (mkCtx syn st o c).scriptIgnoreCodes s := by
    unfold Ctx.suppressed
    simp only [show ((diag Code.block_empty s).severity == Severity.warning) = true from rfl,
      show Ctx.parseWarning (diag Code.block_empty s).code = false from rfl, Bool.not_false,
      Bool.true_and, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact Iff.rfl
  unfold check
  simp only [List.mem_filter, List.mem_append, hsup]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact ⟨h, h'⟩
    · have := (mem_checkClassNames _ _ rfl h).1; cases this
  · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩

open SvelteStatic.Unified in
/-- **The unified check reports `block_empty` exactly when `check` does and `warningFilter` does not
    remove it** (sec-diagnostic-codes, options.compile.warning-filter), in every component, custom
    renderer components included. -/
theorem mem_unified_empty (u : UInput) (c : Component) (sp : Span) :
    (⟨.base .block_empty, sp⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      diag .block_empty sp ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c ∧ Code.block_empty.name ∉ u.filtered := by
  have hall : (⟨.base .block_empty, sp⟩ : XDiagnostic) ∈ checkAll (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c ↔
      diag .block_empty sp ∈ check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c ∧ Code.block_empty.name ∉ u.filtered := by
    have hbase : (⟨.base .block_empty, sp⟩ : XDiagnostic) ∈ (check (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c).map
          XDiagnostic.ofBase ↔ diag .block_empty sp ∈ check (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c := by
      rw [List.mem_map]
      constructor
      · rintro ⟨d, hd, he⟩
        unfold XDiagnostic.ofBase at he
        cases d
        cases he
        exact hd
      · intro h; exact ⟨_, h, rfl⟩
    unfold checkAll
    dsimp only
    rw [List.mem_filter]
    have hnot : ∀ y : XCtx, (⟨.base .block_empty, sp⟩ : XDiagnostic) ∉ y.rules := by
      intro y h
      have := cleanX_rules y _ h _ rfl
      cases this
    have hite : ∀ (b : Bool) (l : List XDiagnostic), (⟨.base .block_empty, sp⟩ : XDiagnostic) ∈
        (if b = true then l.filter (fun d => !XCtx.rendererExempt d.code) else l) ↔
          (⟨.base .block_empty, sp⟩ : XDiagnostic) ∈ l := by
      intro b l
      cases b
      · exact Iff.rfl
      · simp only [↓reduceIte, List.mem_filter,
          show XCtx.rendererExempt (.base .block_empty) = false from rfl, Bool.not_false, and_true]
    rw [hite, List.mem_append, hbase]
    have hf : (!((⟨.base .block_empty, sp⟩ : XDiagnostic).severity == .warning &&
        u.filtered.contains (AnyCode.base .block_empty).name)) = true ↔
          Code.block_empty.name ∉ u.filtered := by
      simp only [show ((⟨.base .block_empty, sp⟩ : XDiagnostic).severity == .warning) = true from rfl,
        Bool.true_and, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact Iff.rfl
    rw [hf]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact ⟨h, h'⟩
      · exact absurd (List.mem_filter.mp h).1 (hnot _)
    · rintro ⟨h, h'⟩
      exact ⟨.inl h, h'⟩
  rw [← hall]
  unfold checkUnifiedFull checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro ((((⟨d, hd, he⟩ | ⟨(⟨d, _, he⟩ | ⟨s, _, he⟩), _⟩) | ⟨s, _, he⟩) | ⟨d, _, he⟩) | ⟨s, _, he⟩)
    · obtain ⟨dc, ds⟩ := d
      unfold UDiag.ofX at he
      split at he
      · cases he; simp_all
      · cases he
    all_goals cases he
  · intro h
    exact .inl (.inl (.inl (.inl ⟨_, h, rfl⟩)))

end SvelteStatic.Pkg09ControlFlow04
