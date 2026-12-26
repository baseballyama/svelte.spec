/-
  Annex D.12 (SvelteElements), package "00-front-07": the compile option `customElement: true` rejects
  no component (conformance.profile.custom-elements).

  `Pkg00Front07Ce.accepted_iff` compares a component with the attribute to one without the attribute
  that is compiled with the same answer to whether it is a custom element component. That alone would
  also hold for a compiler that rejects every custom element component. `enable_accepts` closes this:
  every error of a component with the option is an error of the same component without it, so that a
  component that is accepted as an ordinary component is accepted as a custom element.
-/
import SvelteElements.Pkg00Front07Renderer

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute withOption get_withOption get_withOption_ne)
open SvelteElements.Pkg19CustomElements02 (xctx ofCompile_ceOption)
open SvelteElements.Pkg22CustomRenderers02 (Clean.customElementDiags Clean.disabledDiags
  Clean.checkOptionsAttributes_eq)

/-- The context `x` with the option `customElement` set. -/
def enable (x : Ctx) : Ctx := { x with opts := { x.opts with customElement := true } }

/-- An `if` of lists with larger branches has the elements of the original. -/
theorem ite_mono {α : Type} {d : α} {P : Prop} [Decidable P] {A A' B B' : List α}
    (hA : d ∈ A → d ∈ A') (hB : d ∈ B → d ∈ B') (h : d ∈ if P then A else B) :
    d ∈ if P then A' else B' := by
  split
  · rename_i hp; rw [ite_eq_left hp] at h; exact hA h
  · rename_i hp; rw [ite_eq_right hp] at h; exact hB h

section
variable (x : Ctx)

theorem enable_isCustomElement : (enable x).isCustomElement = true := rfl

/-- `$host()` is the only rune whose placement depends on the option, and the option allows it in
    more places. -/
theorem enable_placement (f : FragOcc) (r : Rune) (p : RefParent) {k : Code}
    (h : (enable x).placementCode f r p = some k) : x.placementCode f r p = some k := by
  cases r with
  | host =>
    unfold Ctx.placementCode at h ⊢
    dsimp only at h ⊢
    have he : (enable x).opts.customElement = true := rfl
    rw [he] at h
    simp only [Bool.true_or, Bool.not_true, Bool.or_false] at h
    split at h
    · rename_i hm; rw [hm, Bool.true_or, ← h]; rfl
    · cases h
  | _ => exact h

/-- `Ctx.callDiags` after its first two steps: `inner` are the errors of `$inspect(...)`, and `t` is the
    rune with the arguments and the rest of the steps. -/
def callBody (r : RefOcc) (site : RefSite) (aw : Bool) (inner : List Diagnostic)
    (t : Option Rune × List Bool × List RefStep) : List Diagnostic :=
  let sp := r.ref.span
  match t.1 with
  | none => []
  | some rune =>
    let parent := if t.2.2.isEmpty then site.parent else .other
    let spreadE := if rune != .inspect && t.2.1.any id then [diag .rune_invalid_spread sp] else []
    let argsE := if Ctx.noArguments rune && !t.2.1.isEmpty then [diag .rune_invalid_arguments sp] else []
    let lenE := if !Ctx.argsAllowed rune t.2.1.length then [diag .rune_invalid_arguments_length sp] else []
    let placeE := (x.placementCode r.occ rune parent).toList.map (fun c => diag c sp)
    let callE :=
      if Ctx.spreadPrecedes rune && !spreadE.isEmpty then spreadE
      else if rune == .host && !argsE.isEmpty then spreadE ++ argsE ++ lenE
      else spreadE ++ argsE ++ lenE ++ placeE
    inner ++ callE ++
    (if (rune == .derived) && aw && !x.opts.experimentalAsync then
      [diag .experimental_async sp] else [])

theorem enable_callBody (r : RefOcc) (site : RefSite) (aw : Bool) (inner : List Diagnostic)
    (t : Option Rune × List Bool × List RefStep) {d : Diagnostic}
    (h : d ∈ callBody (enable x) r site aw inner t) : d ∈ callBody x r site aw inner t := by
  have he : (enable x).opts.experimentalAsync = x.opts.experimentalAsync := rfl
  obtain ⟨o, spread, rest⟩ := t
  cases o with
  | none => cases h
  | some ru =>
    unfold callBody at h ⊢
    dsimp only at h ⊢
    rw [he] at h
    rw [List.mem_append, List.mem_append] at h ⊢
    refine h.imp_left (Or.imp_right (ite_mono id (ite_mono id fun h => ?_)))
    rw [List.mem_append] at h ⊢
    refine h.imp_right fun h => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    rw [Option.mem_toList] at hk
    exact List.mem_map.mpr ⟨k, by rw [Option.mem_toList]; exact enable_placement x _ _ _ hk, rfl⟩

theorem enable_callDiags (r : RefOcc) (site : RefSite) (name : String) (spread : List Bool) (aw : Bool)
    (rest : List RefStep) {d : Diagnostic}
    (h : d ∈ (enable x).callDiags r site name spread aw rest) :
    d ∈ x.callDiags r site name spread aw rest :=
  enable_callBody x r site aw _ _ h

theorem enable_runeDiags (r : RefOcc) {d : Diagnostic} (h : d ∈ (enable x).runeDiags r) :
    d ∈ x.runeDiags r := by
  have key : ∀ site sp (l : List RefStep) (n : String),
      d ∈ Ctx.runeDiags.walk (enable x) r site sp n l → d ∈ Ctx.runeDiags.walk x r site sp n l := by
    intro site sp l
    induction l with
    | nil => intro n h; simpa only [Ctx.runeDiags.walk] using h
    | cons s l ih =>
      intro n h
      cases s with
      | member p =>
        simp only [Ctx.runeDiags.walk] at h ⊢
        exact ite_mono (ih _) id h
      | callee _ _ _ => simp only [Ctx.runeDiags.walk] at h ⊢; exact enable_callDiags x _ _ _ _ _ _ h
      | _ => simpa only [Ctx.runeDiags.walk] using h
  unfold Ctx.runeDiags at h ⊢
  exact key _ _ _ _ h

theorem enable_checkRunes {d : Diagnostic} (h : d ∈ (enable x).checkRunes) : d ∈ x.checkRunes := by
  unfold Ctx.checkRunes at h ⊢
  dsimp only at h ⊢
  simp only [List.mem_append] at h ⊢
  refine h.imp_left (Or.imp_left (Or.imp_left fun h => ?_))
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨r, hr, enable_runeDiags x r h⟩

theorem not_warn {ign : List String} {k : Code} {sp : Span} {d : Diagnostic} (hd : d.severity = .error)
    (hk : k.severity ≠ .error) : d ∉ Ctx.warn ign k sp := by
  unfold Ctx.warn
  split
  · exact List.not_mem_nil
  · rw [List.mem_singleton]; rintro rfl; exact hk hd

/-- The only rule for elements that depends on the option is a warning. -/
theorem enable_legacyElement (v : FragVisit) (ign : List String) (e : Element) {d : Diagnostic}
    (hd : d.severity = .error) (h : d ∈ (enable x).legacyElementDiags v ign e) :
    d ∈ x.legacyElementDiags v ign e := by
  have hr : (enable x).runes = x.runes := rfl
  have hn : ∀ b : Bool, d ∉ (if x.runes && !b then
      Ctx.warn ign .slot_element_deprecated e.span else []) := by
    intro b h
    split at h
    · exact not_warn hd (by decide) h
    · cases h
  unfold Ctx.legacyElementDiags at h ⊢
  dsimp only at h ⊢
  rw [hr] at h
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append,
    List.mem_append, List.mem_append] at h ⊢
  refine h.imp_left (Or.imp_left (Or.imp_left (Or.imp_left (Or.imp_left (Or.imp_left
    (Or.imp_left (ite_mono id fun h => ?_)))))))
  rw [List.mem_append] at h ⊢
  exact .inl (h.resolve_right (hn _))

theorem enable_element (v : FragVisit) (ign : List String) (e : Element) {d : Diagnostic}
    (hd : d.severity = .error) (h : d ∈ (enable x).elementDiags v ign e) :
    d ∈ x.elementDiags v ign e := by
  unfold Ctx.elementDiags at h ⊢
  dsimp only at h ⊢
  rw [List.mem_append] at h ⊢
  exact h.imp_right (enable_legacyElement x v ign e hd)

theorem enable_fragment (v : FragVisit) {d : Diagnostic} (hd : d.severity = .error)
    (h : d ∈ (enable x).fragmentDiags v) : d ∈ x.fragmentDiags v := by
  unfold Ctx.fragmentDiags at h ⊢
  dsimp only at h ⊢
  rw [List.mem_append] at h ⊢
  refine h.imp_left fun h => ?_
  obtain ⟨⟨n, i⟩, hi, h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨(n, i), hi, ?_⟩
  cases n with
  | element e => exact enable_element x v _ e hd h
  | _ => exact h

theorem enable_checkTemplate {d : Diagnostic} (hd : d.severity = .error)
    (h : d ∈ (enable x).checkTemplate) : d ∈ x.checkTemplate := by
  unfold Ctx.checkTemplate at h ⊢
  rw [List.mem_append] at h ⊢
  refine h.imp_left fun h => ?_
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v, hv, enable_fragment x v hd h⟩

theorem enable_checkLegacy {d : Diagnostic} (h : d ∈ (enable x).checkLegacy) : d ∈ x.checkLegacy := by
  have hr : (enable x).reassigned = x.reassigned :=
    funext fun bd => reassigned_congr x (enable x) rfl rfl rfl bd
  have key : ∀ (r s u : Bool) (l : List Diagnostic),
      d ∈ (if (r && (s || (!(enable x).isCustomElement && u))) = true then l else []) →
      d ∈ (if (r && (s || (!x.isCustomElement && u))) = true then l else []) := by
    intro r s u l h
    rw [enable_isCustomElement] at h
    cases r <;> cases s <;> simp_all
  unfold Ctx.checkLegacy at h ⊢
  rw [hr] at h
  dsimp only at h ⊢
  have hm : (enable x).runes = x.runes := rfl
  rw [hm] at h
  refine ite_mono (key _ _ _ _) (fun h => ?_) h
  · rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at h ⊢
    exact h.imp_left (Or.imp_left (Or.imp_left (Or.imp_left (key _ _ _ _))))

/-- The option adds no error to the rules of `check`. -/
theorem enable_base {d : Diagnostic} (hd : d.severity = .error) (h : d ∈ (enable x).base) :
    d ∈ x.base := by
  have hr : ∀ bd, (enable x).reassigned bd = x.reassigned bd :=
    reassigned_congr x (enable x) rfl rfl rfl
  have hi : (enable x).checkImportsExports = x.checkImportsExports := by
    unfold Ctx.checkImportsExports; simp only [hr]; rfl
  have hn : (enable x).checkNonReactive = x.checkNonReactive := by
    unfold Ctx.checkNonReactive; simp only [hr]; rfl
  have hb : (enable x).checkBinds = x.checkBinds := by
    unfold Ctx.checkBinds; simp only [bindTarget_congr x (enable x) rfl]; rfl
  unfold Ctx.base at h ⊢
  rw [hi, hn, hb] at h
  repeat rw [List.mem_append] at h
  repeat rw [List.mem_append]
  exact h.imp_left (Or.imp_left (Or.imp (Or.imp_left (Or.imp_left (Or.imp (Or.imp_left (Or.imp_left
    (Or.imp_right (enable_checkRunes x)))) (enable_checkTemplate x hd)))) (enable_checkLegacy x)))

end

/-! ## The rules of `checkAll` -/

section
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (c : Component)

/-- The component without the attribute `customElement`, with the option set to `b`. -/
abbrev plain0 (b : Bool) : XCtx :=
  xctx syn st jc (withOption co "customElement" b) (withoutAttribute c "customElement")

theorem mkCtx_enable (c : Component) :
    mkCtx syn st (CheckOptions.ofCompile (withOption co "customElement" true)) c =
      enable (mkCtx syn st (CheckOptions.ofCompile (withOption co "customElement" false)) c) := by
  rw [ofCompile_set, ofCompile_set]; rfl

theorem enable_xctx : plain0 syn st jc co c true =
    ⟨enable (plain0 syn st jc co c false).x, jc, withOption co "customElement" true⟩ := by
  unfold plain0 xctx
  rw [mkCtx_enable]

theorem enable_rules {ps : List OptProp} {b0 : Bool} (hco : co = .object ps)
    (h0 : (xctx syn st jc co c).ceOption = some b0)
    (h1 : ∀ b, (plain0 syn st jc co c b).ceOption = some b) {d : XDiagnostic}
    (hd : d.severity = .error) (h : d ∈ (plain0 syn st jc co c true).rules) :
    d ∈ (plain0 syn st jc co c false).rules := by
  have hx := enable_xctx syn st jc co c
  have ho : (plain0 syn st jc co c true).checkCompileOptions =
      (plain0 syn st jc co c false).checkCompileOptions :=
    (checkCompileOptions_change jc hco h0 (h1 true)).trans
      (checkCompileOptions_change jc hco h0 (h1 false)).symm
  have hexp : (plain0 syn st jc co c true).co.get "experimental" =
      (plain0 syn st jc co c false).co.get "experimental" :=
    (get_withOption_ne _ _ (by decide)).trans (get_withOption_ne _ _ (by decide)).symm
  have hat : ∀ n, (plain0 syn st jc co c true).optionsAttr n =
      (plain0 syn st jc co c false).optionsAttr n := fun _ => rfl
  have hdis : Clean.disabledDiags (plain0 syn st jc co c true) =
      Clean.disabledDiags (plain0 syn st jc co c false) := by
    unfold Clean.disabledDiags; rw [hexp, hat]
  have hcr : (plain0 syn st jc co c true).isCustomRenderer =
      (plain0 syn st jc co c false).isCustomRenderer := by
    unfold XCtx.isCustomRenderer; rw [hexp, hat]; rfl
  have hsyn : (plain0 syn st jc co c true).x.syn = (plain0 syn st jc co c false).x.syn := rfl
  have h1 : (plain0 syn st jc co c true).checkTags = (plain0 syn st jc co c false).checkTags := by
    unfold XCtx.checkTags
    simp only [renderDiags_congr _ _ hsyn, debugDiags_congr _ _ hsyn, hcr]
    rw [hx]; rfl
  have h2 : (plain0 syn st jc co c true).checkCustomRenderer =
      (plain0 syn st jc co c false).checkCustomRenderer := by
    unfold XCtx.checkCustomRenderer
    rw [hcr, hat, hx]; rfl
  have h3 : (plain0 syn st jc co c true).checkRuneUsage =
      (plain0 syn st jc co c false).checkRuneUsage := by rw [hx]; rfl
  have h4 : (plain0 syn st jc co c true).checkBindings =
      (plain0 syn st jc co c false).checkBindings := by
    unfold XCtx.checkBindings
    simp only [bindTarget_congr _ _ hsyn]
    rw [hx]; rfl
  have h5 : (plain0 syn st jc co c true).checkStructure =
      (plain0 syn st jc co c false).checkStructure := by rw [hx]; rfl
  have h6 : (plain0 syn st jc co c true).checkPlacement =
      (plain0 syn st jc co c false).checkPlacement := by rw [hx]; rfl
  have h7 : (plain0 syn st jc co c true).checkAutoClosed =
      (plain0 syn st jc co c false).checkAutoClosed := by rw [hx]; rfl
  have h8 : (plain0 syn st jc co c true).checkElements =
      (plain0 syn st jc co c false).checkElements := by rw [hx]; rfl
  have h9 : (plain0 syn st jc co c true).checkTypeScript =
      (plain0 syn st jc co c false).checkTypeScript := by rw [hx]; rfl
  have h10 : (plain0 syn st jc co c true).checkBidi =
      (plain0 syn st jc co c false).checkBidi := by rw [hx]; rfl
  have h11 : (plain0 syn st jc co c true).checkIgnoreWords =
      (plain0 syn st jc co c false).checkIgnoreWords := by rw [hx]; rfl
  have h12 : (plain0 syn st jc co c true).x.c.styles =
      (plain0 syn st jc co c false).x.c.styles := rfl
  have hw := customElementProps_warning (plain0 syn st jc co c true) hd
  unfold XCtx.rules at h ⊢
  rw [Clean.checkOptionsAttributes_eq, customElementDiags_without, ho, hdis, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12] at h
  rw [Clean.checkOptionsAttributes_eq, customElementDiags_without]
  simp only [List.mem_append, hw, or_false] at h
  simp only [List.mem_append]
  grind

end

/-! ## The compiler -/

/-- The input without the option and the component without the attribute: an ordinary component. -/
abbrev ordinary (u : UInput) (c : Component) : Prop :=
  Accepted (setCe u false) (withoutAttribute c "customElement")

/-- **The option rejects no component** (conformance.profile.custom-elements): an ordinary component
    that is accepted is accepted with `customElement: true`. `hcls`: no
    class expression has a name that is a `$` reference (scope.dollar.class-expression: such a name is
    an error of its own). -/
theorem enable_accepts (u : UInput) (c : Component) {ps : List OptProp} {b0 : Bool}
    (hco : u.compileOptions = .object ps) (h0 : (rulesCtx u c).ceOption = some b0)
    (h1 : ∀ b, (rulesCtx (setCe u b) (withoutAttribute c "customElement")).ceOption = some b)
    (hcls : classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c = [])
    (h : ordinary u c) : Accepted (setCe u true) (withoutAttribute c "customElement") := by
  unfold ordinary at h
  rw [accepted_iff_no_error] at h ⊢
  intro d hd he
  have hctx : (setCe u true).ctx (withoutAttribute c "customElement") =
      enable ((setCe u false).ctx (withoutAttribute c "customElement")) := mkCtx_enable _ _ _ _
  have hcr : (rulesCtx (setCe u true) (withoutAttribute c "customElement")).isCustomRenderer =
      (rulesCtx u c).isCustomRenderer := isCustomRenderer_change _
  have hcr' : (rulesCtx (setCe u false) (withoutAttribute c "customElement")).isCustomRenderer =
      (rulesCtx u c).isCustomRenderer := isCustomRenderer_change _
  rcases (mem_compile_error _ _ he).mp hd with ⟨x, hx, rfl, hw⟩ | hr
  · rw [UDiag.severity_ofX] at he
    obtain ⟨hx, hex⟩ := (mem_checkAll_error _ _ _ _ _ _ he).mp hx
    have hoff : ∀ {y : XDiagnostic}, y.severity = .error → isAwaitDiag (UDiag.ofX y) = false →
        ((rulesCtx u c).isCustomRenderer = true → XCtx.rendererExempt y.code = false) →
        y ∈ (check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          (CheckOptions.ofCompile (setCe u false).compileOptions)
          (withoutAttribute c "customElement")).map XDiagnostic.ofBase ∨
          y ∈ (rulesCtx (setCe u false) (withoutAttribute c "customElement")).rules → False := by
      intro y hy hyw hye hm
      refine h (UDiag.ofX y) ((mem_compile_error _ _ (by rw [UDiag.severity_ofX]; exact hy)).mpr
        (.inl ⟨y, (mem_checkAll_error _ _ _ _ _ _ hy).mpr ⟨hm, fun hc => hye ?_⟩, rfl, hyw⟩))
        (by rw [UDiag.severity_ofX]; exact hy)
      rw [← hcr']; exact hc
    have hex' : (rulesCtx u c).isCustomRenderer = true → XCtx.rendererExempt x.code = false :=
      fun hc => hex (hcr.trans hc)
    rcases hx with hx | hx
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hbe : b.severity = .error := he
      rw [mem_check_error _ _ _ hbe, List.mem_append] at hb
      have hb' : b ∈ (enable ((setCe u false).ctx (withoutAttribute c "customElement"))).base ∨
          b ∈ (enable ((setCe u false).ctx (withoutAttribute c "customElement"))).checkClassNames := by
        rw [← hctx]; exact hb
      rcases hb' with hb | hb
      · exact hoff he hw hex' (.inl (List.mem_map.mpr ⟨b, (mem_check_error _ _ _ hbe).mpr
          (List.mem_append_left _ (enable_base _ hbe hb)), rfl⟩))
      · have hn : classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
            (withoutAttribute c "customElement") = [] := hcls
        unfold Ctx.checkClassNames at hb
        have hr : (enable ((setCe u false).ctx (withoutAttribute c "customElement"))).classRefs =
          classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
            (withoutAttribute c "customElement") := rfl
        rw [hr, hn] at hb
        cases hb
    · exact hoff he hw hex' (.inr (enable_rules _ _ _ _ _ hco h0 h1 he hx))
  · refine h d ((mem_compile_error _ _ he).mpr (.inr ?_)) he
    have ha : asyncOption (setCe u true).compileOptions = asyncOption (setCe u false).compileOptions := by
      unfold asyncOption setCe withCo
      dsimp only
      rw [get_withOption_ne _ _ (by decide), get_withOption_ne _ _ (by decide)]
    unfold Rest srcsOf at hr ⊢
    rw [hctx, ha] at hr
    have e1 := (constRef_change (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      u.compileOptions c true).trans (constRef_change (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) u.compileOptions c false).symm
    have e2 := componentDiags_change ((setCe u false).ctx (withoutAttribute c "customElement")) true
      (withoutAttribute c "customElement").options u.groups
    refine hr.imp_left (And.imp_left (Or.imp ?_ (Or.imp_left ?_)))
    · rintro ⟨y, hy, hyd⟩
      exact ⟨y, e2 ▸ hy, hyd⟩
    · rintro ⟨y, hy, hyd⟩
      exact ⟨y, e1 ▸ hy, hyd⟩

/-- **conformance.profile.custom-elements** and **conformance.profile.custom-elements.gated**, on the
    plain component: when the component is accepted without the attribute and without the option, then
    it is accepted with every valid value of the attribute, whether or not the option is set. So
    neither the attribute nor the option nor being a custom element component is a reason to reject.
    `h1` says that `setCe` sets the option. -/
theorem custom_element_accepts (u : UInput) (c : Component) {a : Attribute} {ps : List OptProp}
    {b0 : Bool} (hco : u.compileOptions = .object ps) (hs : Sole "customElement" c.options a)
    (h0 : (rulesCtx u c).ceOption = some b0)
    (h1 : ∀ b, (rulesCtx (setCe u b) (withoutAttribute c "customElement")).ceOption = some b)
    (hcls : classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c = [])
    (hv : ValidValue (uSyn u.groups u.syntax) a.value) (h : ordinary u c) : Accepted u c := by
  refine (accepted_iff u c hco hs h0 (h1 _)).mpr ⟨hv, ?_⟩
  cases isCe u c with
  | false => exact h
  | true => exact enable_accepts u c hco h0 h1 hcls h

end SvelteElements.Pkg00Front07
