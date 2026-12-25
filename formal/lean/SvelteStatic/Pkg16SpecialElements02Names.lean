/-
  Annex D.5 (SvelteStatic), package 16-special-elements-02: the names of the bindings on
  `svelte:window`, `svelte:document` and `svelte:body`, for `checkAll`, the function that the
  subcommand `check-codes` of `svelte-model` runs (svelte-window.directives-allowed,
  svelte-document.directives-allowed, svelte-body.directives-allowed).

  `bind_code_source`: `checkAll` reports `bind_invalid_name` or `bind_invalid_target` only for a
  `bind:` directive that ValidateBindTarget rejects, at that directive; no other group of rules
  gives these codes (`Names.*_clean`). `host_binding_codes` and `host_bindings_accepted`: so the
  bindings that the clauses list never cause them.
-/
import SvelteStatic.Pkg16SpecialElements02Accept

namespace SvelteStatic.Pkg16SpecialElements02

open SvelteCore
open SvelteStatic.Pkg91AnnexBLegacy01 (HostElement kind_beq)

/-! ## No other group of rules reports the codes -/

namespace Names

/-- A code other than `bind_invalid_name` and `bind_invalid_target`
    (sec-bind-targets-early-errors). -/
def ok : AnyCode → Bool
  | .ext .bind_invalid_name | .ext .bind_invalid_target => false
  | _ => true

/-- No diagnostic of `l` has one of the two codes (sec-bind-targets-early-errors). -/
def XClean (l : List XDiagnostic) : Prop := ∀ d ∈ l, ok d.code = true

/-- An optional diagnostic does not have one of the two codes (sec-bind-targets-early-errors). -/
def XCleanO (o : Option XDiagnostic) : Prop := ∀ d, o = some d → ok d.code = true

/-- An optional code is not one of the two codes (sec-bind-targets-early-errors). -/
def XCleanC (o : Option XCode) : Prop := ∀ c, o = some c → ok (.ext c) = true

/-- The error or the warnings of the validation of the compile options do not include the codes
    (sec-bind-targets-early-errors, sec-validatecompileoptions). -/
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
syntax "names1602" : tactic
macro_rules
  | `(tactic| names1602) => `(tactic| repeat' (first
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
    refine append (append (append hws ?_) ?_) ?_ <;> names1602

theorem validateTagName_clean (t : Option String) : XCleanC (XCtx.validateTagName t) := by
  unfold XCtx.validateTagName; names1602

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
      · names1602
    · exact nil
  · names1602

/-! ### The template and the scripts -/

theorem checkCustomElementProps_clean : XClean y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps; names1602
theorem checkStructure_clean : XClean y.checkStructure := by unfold XCtx.checkStructure; names1602
theorem checkPlacement_clean : XClean y.checkPlacement := by
  unfold XCtx.checkPlacement XCtx.elementPlacement XCtx.textPlacement XCtx.placementDiag; names1602
theorem checkAutoClosed_clean : XClean y.checkAutoClosed := by unfold XCtx.checkAutoClosed; names1602
theorem checkElements_clean : XClean y.checkElements := by
  unfold XCtx.checkElements XCtx.elementDiags; names1602
theorem checkRuneUsage_clean : XClean y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage; names1602
theorem checkTags_clean : XClean y.checkTags := by
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags; names1602
theorem checkCustomRenderer_clean : XClean y.checkCustomRenderer := by
  unfold XCtx.checkCustomRenderer; names1602
theorem checkTypeScript_clean : XClean y.checkTypeScript := by unfold XCtx.checkTypeScript; names1602
theorem checkBidi_clean : XClean y.checkBidi := by unfold XCtx.checkBidi; names1602
theorem ignoreWordCode_clean (w : String) : XCleanC (ignoreWordCode w) := by
  unfold ignoreWordCode; names1602
theorem wordDiags_clean (d : String) (sp : Span) : XClean (y.wordDiags d sp) := by
  have h := ignoreWordCode_clean
  unfold XCtx.wordDiags; names1602
  all_goals exact h _
theorem checkIgnoreWords_clean : XClean y.checkIgnoreWords := by
  have h := wordDiags_clean y
  unfold XCtx.checkIgnoreWords XCtx.htmlIgnoreDiags; names1602
  all_goals exact h _ _

theorem complexDiags_clean (c : CssComplexSelector) (b : Bool) : XClean (Css.complexDiags c b) := by
  unfold Css.complexDiags; names1602
theorem ruleDiags_clean (a b : Bool) (l : CssSelectorList) (bl : List CssNode) (sp : Span) :
    XClean (Css.ruleDiags a b l bl sp) := by
  have h := complexDiags_clean
  unfold Css.ruleDiags; names1602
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

end Names

open Names

/-! ## The source of the two codes -/

/-- The two codes of ValidateBindTarget for a binding name (sec-validatebindtarget): the name is no
    binding name at all, or none of the element. -/
def NameCode (k : XCode) : Prop := k = .bind_invalid_name ∨ k = .bind_invalid_target

theorem nameCode_not_ok {k : XCode} (h : NameCode k) : ok (.ext k) = false := by
  rcases h with rfl | rfl <;> rfl

/-- A code for a binding name comes from ValidateBindTarget for a `bind:` directive of a visited
    element (sec-bind-targets-early-errors). -/
theorem mem_checkBindings (y : XCtx) {k : XCode} (hk : NameCode k) {s : Span}
    (h : xdiag k s ∈ y.checkBindings) : ∃ v ∈ y.x.visits, ∃ e, Node.element e ∈ v.nodes ∧
      ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.span = s ∧
        ∃ en, XCtx.boundElementName e = some en ∧ XCtx.validateBindTarget d e en = some k := by
  have no : ∀ {l : List XDiagnostic}, XClean l → xdiag k s ∈ l → False := fun h hd => by
    have := h _ hd; rw [show (xdiag k s).code = .ext k from rfl, nameCode_not_ok hk] at this; cases this
  unfold XCtx.checkBindings at h
  dsimp only at h
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
  have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
  dsimp only at h
  split at h
  · rename_i e
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i d
      split at h
      · cases h
      · rename_i hb
        have hb : d.kind = .bind := by
          rw [← kind_beq]
          cases h' : (d.kind == .bind) with
          | true => rfl
          | false => exact absurd (by rw [bne, h']; rfl) hb
        rcases List.mem_append.mp h with h | h
        · split at h
          · rename_i en he
            obtain ⟨c, hc, h⟩ := List.mem_map.mp h
            cases h
            exact ⟨v, hv, e, hn', d, hi, hb, rfl, en, he, by simpa using hc⟩
          · cases h
        · exact (no (by names1602) h).elim
    · cases h
  · cases h

/-- **The source of the codes for binding names, for the whole of `check-codes`**
    (sec-bind-targets-early-errors): for every component, all options and all answers of the
    oracles, `bind_invalid_name` or `bind_invalid_target` at `s` is reported only for a `bind:`
    directive at `s` of an element of the template that ValidateBindTarget rejects with it. -/
theorem bind_code_source (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) {k : XCode} (hk : NameCode k) {s : Span}
    (h : xdiag k s ∈ checkAll syn st jc co filtered c) :
    ∃ e a, Placed c e a ∧ ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.span = s ∧
      ∃ en, XCtx.boundElementName e = some en ∧ XCtx.validateBindTarget d e en = some k := by
  have no : ∀ {l : List XDiagnostic}, XClean l → xdiag k s ∈ l → False := fun h hd => by
    have := h _ hd; rw [show (xdiag k s).code = .ext k from rfl, nameCode_not_ok hk] at this; cases this
  have h : xdiag k s ∈ (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase ∨
      xdiag k s ∈ (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).rules := by
    unfold checkAll at h
    dsimp only at h
    have h := (List.mem_filter.mp h).1
    split at h
    · exact (List.mem_append.mp (List.mem_filter.mp h).1).imp id fun h => (List.mem_filter.mp h).1
    · exact (List.mem_append.mp h).imp id fun h => (List.mem_filter.mp h).1
  rcases h with h | h
  · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  · unfold XCtx.rules at h
    simp only [List.mem_append] at h
    rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact (no (checkCompileOptions_clean _) h).elim
    · exact (no (checkOptionsAttributes_clean _) h).elim
    · exact (no (checkCustomElementProps_clean _) h).elim
    · exact (no (checkStructure_clean _) h).elim
    · exact (no (checkPlacement_clean _) h).elim
    · exact (no (checkAutoClosed_clean _) h).elim
    · exact (no (checkElements_clean _) h).elim
    · obtain ⟨v, hv, e, he, h⟩ := mem_checkBindings _ hk h
      exact ⟨e, _, (mem_fragVisits_iff st c e _).mp ⟨v, hv, he, rfl⟩, h⟩
    · exact (no (checkTags_clean _) h).elim
    · exact (no (checkCustomRenderer_clean _) h).elim
    · exact (no (checkRuneUsage_clean _) h).elim
    · exact (no (checkTypeScript_clean _) h).elim
    · exact (no (checkBidi_clean _) h).elim
    · exact (no (checkIgnoreWords_clean _) h).elim
    · exact (no (Names.flatMap (fun _ => nodesDiags_clean _ _ _)) h).elim

/-! ## The bindings of the three elements -/

/-- The bindings that svelte-window.directives-allowed, svelte-document.directives-allowed and
    svelte-body.directives-allowed accept by name: those of the lists of sec-svelte-window-early-errors
    and sec-svelte-document-early-errors, and `this` on all three elements. -/
def HostBinding (e : Element) (n : String) : Prop :=
  n = "this" ∨
  (e.form = .special .window ∧ n ∈ ["innerWidth", "innerHeight", "outerWidth", "outerHeight",
    "scrollX", "scrollY", "online", "devicePixelRatio"]) ∨
  (e.form = .special .document ∧ n ∈ ["activeElement", "fullscreenElement", "pointerLockElement",
    "visibilityState"])

/-- ValidateBindTarget accepts them (sec-validatebindtarget). -/
theorem hostBinding_valid {e : Element} {d : Directive} (hb : HostBinding e d.name) {en : String}
    (he : XCtx.boundElementName e = some en) : XCtx.validateBindTarget d e en = none := by
  rcases hb with h | ⟨hf, h⟩ | ⟨hf, h⟩
  · exact validateBindTarget_this d e en h
  · rw [XCtx.boundElementName, hf] at he; cases he
    refine window_binding_names d e ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h | h | h | h | h <;> simp [h]
  · rw [XCtx.boundElementName, hf] at he; cases he
    refine document_binding_names d e ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h <;> simp [h]

/-- **svelte-window.directives-allowed, svelte-document.directives-allowed,
    svelte-body.directives-allowed, the binding names, for the whole of `check-codes`**: in every
    component, if one of the two codes is reported at `s`, then there is a `bind:` directive at `s`
    that is not one of the bindings of the three elements. -/
theorem host_binding_codes (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) {k : XCode} (hk : NameCode k) {s : Span}
    (h : xdiag k s ∈ checkAll syn st jc co filtered c) :
    ∃ e a, Placed c e a ∧ ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.span = s ∧
      ¬ HostBinding e d.name := by
  obtain ⟨e, a, hp, d, hd, hb, hs, en, he, hv⟩ := bind_code_source syn st jc co filtered c hk h
  refine ⟨e, a, hp, d, hd, hb, hs, fun hn => ?_⟩
  rw [hostBinding_valid hn he] at hv; cases hv

/-- **The same as an acceptance**: a component whose bindings are all bindings of
    `HostBinding` has neither `bind_invalid_name` nor `bind_invalid_target`, whatever else it
    contains (svelte-window.directives-allowed, svelte-document.directives-allowed,
    svelte-body.directives-allowed). -/
theorem host_bindings_accepted (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component)
    (hb : ∀ e a, Placed c e a → ∀ d, .directive d ∈ e.attributes → d.kind = .bind →
      HostBinding e d.name) :
    ∀ x ∈ checkAll syn st jc co filtered c,
      x.code ≠ .ext .bind_invalid_name ∧ x.code ≠ .ext .bind_invalid_target := by
  rintro ⟨code, s⟩ hx
  have key : ∀ k, NameCode k → code ≠ .ext k := by
    rintro k hk rfl
    obtain ⟨e, a, hp, d, hd, hkd, -, hn⟩ := host_binding_codes syn st jc co filtered c hk hx
    exact hn (hb e a hp d hd hkd)
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

end SvelteStatic.Pkg16SpecialElements02
