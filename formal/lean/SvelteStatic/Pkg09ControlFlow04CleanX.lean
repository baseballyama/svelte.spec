/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: `bind_invalid_each_rest` (each.bind-rest) is
  reported only by `XCtx.checkBindings`. `XClean l` says that no diagnostic of `l` has this code.
  Every other group of rules of `checkAll` is clean. The lemmas have the form of those of
  `Pkg04State01Usage.lean`, for another code.
-/
import SvelteStatic.Pkg09ControlFlow04Clean

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore

/-- The code of each.bind-rest. -/
def watchedX : XCode → Bool
  | .bind_invalid_each_rest => true
  | _ => false

namespace X

/-- A code that is not watched. -/
def ok : AnyCode → Bool
  | .ext k => !watchedX k
  | _ => true

/-- No diagnostic of `l` has a code. -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have a code. -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not a code. -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include a
    code (sec-validatecompileoptions). -/
def XCleanE : Except XCode (List AnyCode) → Prop
  | .error c => ok (.ext c) = true
  | .ok l => ∀ c ∈ l, ok c = true

theorem nil : XClean [] := fun _ h => by cases h

theorem cons {d : XDiagnostic} {l : List XDiagnostic} (h : ok d.code = true) (hl : XClean l) :
    XClean (d :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hl e he

theorem append {l l' : List XDiagnostic} (h : XClean l) (h' : XClean l') : XClean (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem flatMap {α : Type} {l : List α} {f : α → List XDiagnostic} (h : ∀ a, XClean (f a)) :
    XClean (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem map {α : Type} {l : List α} {f : α → XDiagnostic} (h : ∀ a, ok (f a).code = true) :
    XClean (l.map f) := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  exact h a

theorem filterMap {α : Type} {l : List α} {f : α → Option XDiagnostic} (h : ∀ a, XCleanO (f a)) :
    XClean (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem warn {ign : List String} {code : XCode} {sp : Span} (h : ok (.ext code) = true) :
    XClean (XCtx.warn ign code sp) := by
  unfold XCtx.warn
  split
  · exact nil
  · exact cons h nil

theorem noneO : XCleanO none := fun _ h => by cases h
theorem someO {d : XDiagnostic} (h : ok d.code = true) : XCleanO (some d) := by
  intro e he; cases he; exact h
theorem noneC : XCleanC none := fun _ h => by cases h
theorem someC {c : XCode} (h : ok (.ext c) = true) : XCleanC (some c) := by
  intro e he; cases he; exact h

theorem mapO {o : Option XCode} {sp : Span} (h : XCleanC o) : XCleanO (o.map (xdiag · sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c => cases hd; exact h c rfl

theorem toListMap {o : Option XCode} {sp : Span} (h : XCleanC o) :
    XClean (o.toList.map (fun c => xdiag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c =>
    simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hd
    subst hd; exact h c rfl

/-- Decides `XClean` by the structure of the list: every diagnostic in it is written with its
    code. -/
syntax "tagxclean" : tactic
macro_rules
  | `(tactic| tagxclean) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact nil
      | with_reducible exact noneO
      | with_reducible exact noneC
      | with_reducible exact warn rfl
      | with_reducible exact someO rfl
      | with_reducible exact someC rfl
      | with_reducible exact map (fun _ => rfl)
      | with_reducible refine append ?_ ?_
      | with_reducible refine cons rfl ?_
      | with_reducible refine flatMap (fun _ => ?_)
      | with_reducible refine filterMap (fun _ => ?_)
      | with_reducible refine toListMap ?_
      | with_reducible refine mapO ?_
      | split
      | dsimp only))

/-! ### The compile options -/

theorem validateFlat_clean (rows : List (String × Options.Accept)) (o : OptValue) :
    XCleanE (Options.validateFlat rows o) := by
  unfold Options.validateFlat
  split
  · split
    · rfl
    · split
      · rfl
      · intro c hc; cases hc
  · rfl

theorem checkValue_clean (a : Options.Accept) (v : OptValue) : XCleanE (Options.checkValue a v) := by
  unfold Options.checkValue
  split
  · intro c hc; cases hc
  · split
    · exact validateFlat_clean _ _
    · exact validateFlat_clean _ _
    · split
      · intro c hc; cases hc
      · rfl

theorem foldlM_clean (o : OptValue) : ∀ (rows : List (String × Options.Accept)) (acc : List AnyCode),
    (∀ c ∈ acc, ok c = true) →
    XCleanE (rows.foldlM (fun acc (k, a) => do
      let w ← Options.checkValue a (o.get k)
      pure (acc ++ w)) acc)
  | [], acc, h => h
  | (k, a) :: rows, acc, h => by
    rw [List.foldlM_cons]
    have hv := checkValue_clean a (o.get k)
    dsimp only
    cases hc : Options.checkValue a (o.get k) with
    | error e => rw [hc] at hv; exact hv
    | ok w =>
      rw [hc] at hv
      show XCleanE (List.foldlM _ (acc ++ w) rows)
      refine foldlM_clean o rows (acc ++ w) ?_
      intro c hc'
      rcases List.mem_append.mp hc' with h' | h'
      · exact h c h'
      · exact hv c h'

theorem validate_clean (o : OptValue) : XCleanE (Options.validate o) := by
  unfold Options.validate
  split
  · rename_i ps
    split
    · rfl
    · have hf := foldlM_clean (.object ps) Options.topRows [] (fun _ h => by cases h)
      revert hf
      generalize (List.foldlM _ _ _ : Except XCode (List AnyCode)) = r
      intro hf
      cases r with
      | error e => exact hf
      | ok ws =>
        simp only [bind, Except.bind]
        split
        · rfl
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rcases List.mem_append.mp hc with hc | hc
            · exact hf c hc
            · obtain ⟨⟨k, c'⟩, hm, hc⟩ := List.mem_filterMap.mp hc
              split at hc
              · cases hc
                simp only [Options.removedWarnings, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
                  or_false] at hm
                rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
              · cases hc
          · unfold Options.otherWarnings at hc
            simp only [List.mem_append] at hc
            rcases hc with (hc | hc) | hc <;> split at hc <;>
              first | (cases hc; done) | (rw [List.mem_singleton] at hc; subst hc; rfl)
  · rfl

variable (y : XCtx)

theorem checkCompileOptions_clean : XClean y.checkCompileOptions := by
  have h := validate_clean y.co
  unfold XCtx.checkCompileOptions
  split
  · rename_i c hc; rw [hc] at h; exact cons h nil
  · rename_i ws hw
    rw [hw] at h
    have hws : XClean (ws.map (fun c => (⟨c, noSpan⟩ : XDiagnostic))) := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact h c hc
    dsimp only
    refine append (append (append hws ?_) ?_) ?_ <;> tagxclean

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; tagxclean

theorem ite_error {α : Type} {b : Bool} {c c' : XCode} {e : Except XCode α}
    (h : (if (!b) = true then .error c' else e) = .error c) (h' : ok (.ext c') = true)
    (he : e = .error c → ok (.ext c) = true) : ok (.ext c) = true := by
  cases b
  · cases h; exact h'
  · exact he h

theorem readCustomElement_clean (a : Attribute) {c : XCode} (h : y.readCustomElement a = .error c) :
    ok (.ext c) = true := by
  have ht := validateTagName_clean
  unfold XCtx.readCustomElement at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hv; cases h; exact ht _ _ hv
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · dsimp only at h
          split at h
          · rename_i hv
            cases h
            split at hv
            · split at hv
              · exact ht _ _ hv
              · cases hv; rfl
            · cases hv
          · refine ite_error h rfl (fun h => ?_)
            refine ite_error h rfl (fun h => ?_)
            cases h
      · cases h; rfl

theorem checkOptionsAttributes_clean : XClean y.checkOptionsAttributes := by
  unfold XCtx.checkOptionsAttributes
  refine append ?_ ?_
  · split
    · split
      · rename_i hc; exact cons (readCustomElement_clean y _ hc) nil
      · tagxclean
    · exact nil
  · tagxclean

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; tagxclean
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; tagxclean
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; tagxclean
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; tagxclean
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; tagxclean
theorem validateBindTarget_clean (d : Directive) (e : Element) (en : String) :
    XCleanC (XCtx.validateBindTarget d e en) := by
  unfold XCtx.validateBindTarget
  dsimp only
  split
  · exact someC rfl
  · split
    · rename_i h; intro c' hc; cases hc
      split at h <;> split at h <;> first | (cases h; done) | (cases h; rfl)
    · split
      · rename_i h; intro c' hc; cases hc
        repeat' split at h
        all_goals first | (cases h; done) | (cases h; rfl)
      · tagxclean
theorem renderDiags_clean (r : RenderTag) : XClean (y.renderDiags r) := by
  unfold XCtx.renderDiags; tagxclean
theorem debugDiags_clean (r : DebugTag) : XClean (y.debugDiags r) := by
  unfold XCtx.debugDiags; tagxclean
theorem checkTags_clean : XClean y.checkTags := by
  have h1 := renderDiags_clean y
  have h2 := debugDiags_clean y
  unfold XCtx.checkTags; tagxclean
  all_goals first | exact h1 _ | exact h2 _
theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by unfold XCtx.checkRuneUsage; tagxclean
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; tagxclean
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; tagxclean
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; tagxclean
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; tagxclean
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; tagxclean
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; tagxclean
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; tagxclean
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; tagxclean
  all_goals exact h _ _

mutual
theorem nodesDiags_clean (a b : Bool) : ∀ l, XClean (Css.nodesDiags a b l)
  | [] => by simp only [Css.nodesDiags]; exact nil
  | n :: ns => by
    simp only [Css.nodesDiags]
    exact append (nodeDiags_clean a b n) (nodesDiags_clean a b ns)
theorem nodeDiags_clean (a b : Bool) : ∀ n, XClean (Css.nodeDiags a b n)
  | .rule ⟨l, block, sp⟩ => by
    simp only [Css.nodeDiags]
    exact append (ruleDiags_clean _ _ _ _ _) (nodesDiags_clean _ _ block)
  | .atRule ⟨_, _, some block, _⟩ => by simp only [Css.nodeDiags]; exact nodesDiags_clean a b block
  | .atRule ⟨_, _, none, _⟩ => by simp only [Css.nodeDiags]; exact nil
  | .declaration _ => by simp only [Css.nodeDiags]; exact nil
end

end X

open SvelteStatic.Unified

/-- The context of the extended rules of `checkUnifiedFull` (sec-annex-d-static-codes). -/
def xctx (u : UInput) (c : Component) : XCtx := ⟨u.ctx c, u.codes, u.compileOptions⟩

/-- `checkUnifiedFull` reports `bind_invalid_each_rest` exactly when `XCtx.checkBindings` does, and
    neither a comment of JavaScript nor `warningFilter` removes it. -/
theorem unified_rest_iff (u : UInput) (c : Component) (s : Span) :
    (⟨.ext .bind_invalid_each_rest, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      xdiag .bind_invalid_each_rest s ∈ (xctx u c).checkBindings ∧
        XCode.bind_invalid_each_rest.name ∉ (u.ctx c).scriptIgnoreCodes s ∧
        XCode.bind_invalid_each_rest.name ∉ u.filtered := by
  have hall : (⟨.ext .bind_invalid_each_rest, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      xdiag .bind_invalid_each_rest s ∈ checkAll (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c := by
    unfold checkUnifiedFull checkUnified
    simp only [List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro ((((⟨d, hd, he⟩ | ⟨(⟨d, _, he⟩ | ⟨s, _, he⟩), _⟩) | ⟨s, _, he⟩) | ⟨d, _, he⟩) |
        ⟨s, _, he⟩)
      · obtain ⟨dc, ds⟩ := d
        unfold UDiag.ofX at he
        split at he
        · cases he
        · rename_i hc; cases he; cases hc; exact hd
      all_goals cases he
    · intro h; exact .inl (.inl (.inl (.inl ⟨_, h, rfl⟩)))
  rw [hall]
  have no : ∀ {l : List XDiagnostic}, X.XClean l → ¬ xdiag .bind_invalid_each_rest s ∈ l := by
    intro l hl h
    have := hl _ h
    cases this
  have hbase : ¬ xdiag .bind_invalid_each_rest s ∈ (check (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c).map
        XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have hcss : ¬ xdiag .bind_invalid_each_rest s ∈
      (xctx u c).x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet) :=
    no (X.flatMap (fun _ => X.nodesDiags_clean _ _ _))
  have hrules : xdiag .bind_invalid_each_rest s ∈ (xctx u c).rules ↔
      xdiag .bind_invalid_each_rest s ∈ (xctx u c).checkBindings := by
    unfold XCtx.rules
    simp only [List.mem_append, no (X.checkCompileOptions_clean _),
      no (X.checkOptionsAttributes_clean _), no (X.checkCustomElementProps_clean _),
      no (X.checkStructure_clean _), no (X.checkPlacement_clean _),
      no (X.checkAutoClosed_clean _), no (X.checkElements_clean _), no (X.checkTags_clean _),
      no (X.checkRuneUsage_clean _), no (X.checkCustomRenderer_clean _),
      no (X.checkTypeScript_clean _), no (X.checkBidi_clean _), no (X.checkIgnoreWords_clean _),
      hcss, false_or, or_false]
  have hs : ((xdiag .bind_invalid_each_rest s).severity == Severity.warning) = true := rfl
  have hex : XCtx.rendererExempt (xdiag .bind_invalid_each_rest s).code = false := rfl
  have hn : (xdiag .bind_invalid_each_rest s).code.name = XCode.bind_invalid_each_rest.name := rfl
  have hsp : (xdiag .bind_invalid_each_rest s).span = s := rfl
  rw [← hrules]
  unfold checkAll xctx UInput.ctx
  dsimp only
  split <;> simp [List.mem_filter, List.mem_append, hbase, hs, hex, hn, hsp] <;>
    exact fun _ => and_comm

end SvelteStatic.Pkg09ControlFlow04
