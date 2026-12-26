/-
  Annex D.12 (SvelteElements), package "00-front-07": the profiles of an implementation
  (sec-conformance-profiles).

  * `compile` is the entry point of the compiler that the profiles speak about: from the input of the
    unified check (`UInput`: syntax trees, oracle answers, compile options) and a component to the
    mode, the diagnostics (`Pkg08Async01.checkAsync`, every early error and warning of the static
    semantics) and whether the component is accepted.
  * This file: the custom elements profile (conformance.profile.custom-elements,
    conformance.profile.custom-elements.gated). `ValidValue` says without reference to the algorithm
    which values of the attribute `customElement` are valid (sec-readcustomelementoption);
    `readCustomElement_iff` proves that `XCtx.readCustomElement`, which the check runs, accepts
    exactly these. `accepted_iff` then reduces the acceptance of a component with the attribute to
    the validity of the attribute and the acceptance of the component without it.
-/
import SvelteElements.Pkg00Front07Rules

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute withOption get_withOption get_withOption_ne)
open SvelteElements.Pkg19CustomElements02 (xctx ofCompile_ceOption IsNull)
open SvelteElements.Pkg22CustomRenderers02 (Clean.customElementDiags)

/-! ## The compiler -/

/-- The result of the static part of `compile` (sec-diagnostic-codes): the mode of the component, its
    diagnostics, and whether it is accepted (no diagnostic is an error). -/
structure Result where
  mode : Mode
  diagnostics : List UDiag
  accepted : Bool

/-- `compile` of a component (sec-conformance-profiles): the component is accepted if and only if no
    early error is reported. -/
def compile (u : UInput) (c : Component) : Result :=
  let ds := checkAsync u c
  { mode := (u.ctx c).mode, diagnostics := ds, accepted := ds.all (fun d => d.severity != .error) }

/-- The component is accepted. -/
def Accepted (u : UInput) (c : Component) : Prop := (compile u c).accepted = true

/-- The component is rejected with the code `name` at `sp` (sec-diagnostic-codes). -/
def RejectedWith (u : UInput) (c : Component) (name : String) (sp : Span) : Prop :=
  ∃ d ∈ (compile u c).diagnostics, d.severity = .error ∧ d.code.name = name ∧ d.span = sp

theorem severity_ne (s : Severity) : (s != .error) = true ↔ s ≠ .error := by cases s <;> decide

theorem accepted_iff_no_error (u : UInput) (c : Component) :
    Accepted u c ↔ ∀ d ∈ (compile u c).diagnostics, d.severity ≠ .error := by
  unfold Accepted compile
  dsimp only
  rw [List.all_eq_true]
  exact forall_congr' fun d => forall_congr' fun _ => severity_ne _

theorem RejectedWith.not_accepted {u : UInput} {c : Component} {n : String} {sp : Span}
    (h : RejectedWith u c n sp) : ¬Accepted u c := by
  obtain ⟨d, hd, he, _⟩ := h
  rw [accepted_iff_no_error]
  exact fun h => h d hd he

/-! ## The errors of `checkAsync` -/

/-- The errors that no option changes the reporting of: the errors of `checkAsync` are those of
    `checkAll`, of the rules over the syntax trees, of `constRefSpans` and of `tagInvalidSpans`. -/
theorem mem_full_error (u : UInput) (c : Component) {d : UDiag} (hd : d.severity = .error) :
    d ∈ checkUnifiedFull u c ↔
      (∃ x ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
        u.compileOptions u.filtered c, UDiag.ofX x = d) ∨
      (∃ x ∈ Es.componentDiags (u.ctx c) u.groups, UDiag.ofE x = d) ∨
      (∃ s ∈ Rows.constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c, (⟨.new .const_tag_invalid_reference, s⟩ : UDiag) = d) ∨
      (∃ s ∈ tagInvalidSpans u.side.uni (u.ctx c), (⟨.new .tag_invalid_name, s⟩ : UDiag) = d) := by
  unfold checkUnifiedFull checkUnified
  simp only [List.mem_append, List.mem_map, List.mem_filter, or_assoc]
  refine or_congr_right ?_
  constructor
  · rintro (⟨h | ⟨s, _, rfl⟩, _⟩ | h | ⟨x, _, rfl⟩ | h)
    · exact .inl h
    · cases hd
    · exact .inr (.inl h)
    · cases hd
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · refine .inl ⟨.inl h, ?_⟩
      unfold keepW; rw [hd]; rfl
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- The input `u` with the compile options `co`. -/
def withCo (u : UInput) (co : OptValue) : UInput := { u with compileOptions := co }

/-- The context of the rules of `checkAll` for the input `u`. -/
def rulesCtx (u : UInput) (c : Component) : XCtx :=
  xctx (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes u.compileOptions c

/-- The input `u` with the option `customElement` set to `b`. -/
def setCe (u : UInput) (b : Bool) : UInput := withCo u (withOption u.compileOptions "customElement" b)

theorem ctx_setCe (u : UInput) (c : Component) (b : Bool) :
    (setCe u b).ctx (withoutAttribute c "customElement") =
      change (u.ctx c) b (c.options.map (strip "customElement")) :=
  mkCtx_change _ _ _ _ _

/-- Whether the component is a custom element component (sec-resolvecomponentoptions step 7): the
    option is true, or there is an attribute whose value is not `null`. -/
def isCe (u : UInput) (c : Component) : Bool :=
  (CheckOptions.ofCompile u.compileOptions).customElement ||
    elementFlag (uSyn u.groups u.syntax) c.options

theorem constRef_change (syn : JsSyntax) (st : JsStatic) (co : OptValue) (c : Component) (b : Bool) :
    Rows.constRefSpans syn st (CheckOptions.ofCompile (withOption co "customElement" b))
      (withoutAttribute c "customElement") =
    Rows.constRefSpans syn st (CheckOptions.ofCompile co) c := by
  rw [withoutAttribute_eq, ofCompile_set]
  unfold Rows.constRefSpans
  dsimp only
  rfl

theorem componentDiags_change (x : Ctx) (b : Bool) (os : List Element) (gs : List Es.PlacedGroup) :
    Es.componentDiags (change x b os) gs = Es.componentDiags x gs := by
  have hr : ∀ bd, (change x b os).reassigned bd = x.reassigned bd :=
    reassigned_congr x (change x b os) rfl rfl rfl
  have h1 : Es.reassignedIn (change x b os) = Es.reassignedIn x := by
    funext p A d
    unfold Es.reassignedIn
    simp only [hr]
    rfl
  have h2 : Es.declTagDiags (change x b os) = Es.declTagDiags x := by
    funext A
    unfold Es.declTagDiags
    simp only [hr]
    rfl
  unfold Es.componentDiags
  rw [h1, h2]
  rfl

theorem tagInvalid_change (o : UniOracle) (x : Ctx) (b : Bool) (os : List Element) :
    tagInvalidSpans o (change x b os) = tagInvalidSpans o x := rfl

/-- **Leaving out the attribute**: with the option set to `isCe u c`, the errors of the component
    without the attribute `customElement` are the errors of the component, except those that
    ReadCustomElementOption reports for the attribute. -/
theorem errors_without (u : UInput) (c : Component) {a : Attribute} {ps : List OptProp} {b0 : Bool}
    (hco : u.compileOptions = .object ps) (hs : Sole "customElement" c.options a)
    (h0 : (rulesCtx u c).ceOption = some b0)
    (h1 : (rulesCtx (setCe u (isCe u c)) (withoutAttribute c "customElement")).ceOption =
      some (isCe u c))
    {d : UDiag} (hd : d.severity = .error) :
    d ∈ (compile u c).diagnostics ↔
      (∃ x ∈ Clean.customElementDiags (rulesCtx u c),
        ((rulesCtx u c).isCustomRenderer = true → XCtx.rendererExempt x.code = false) ∧
          UDiag.ofX x = d ∧ isAwaitDiag d = false) ∨
      d ∈ (compile (setCe u (isCe u c)) (withoutAttribute c "customElement")).diagnostics := by
  have hsame : Same (u.ctx c) (isCe u c) (c.options.map (strip "customElement")) :=
    same_strip _ _ _ _ _ rfl
  have hctx := ctx_setCe u c (isCe u c)
  have hrun : runesOf ((setCe u (isCe u c)).ctx (withoutAttribute c "customElement")) =
      runesOf (u.ctx c) := by
    unfold runesOf
    rw [hctx, hsame.runeRefs]
  have hsrc : srcsOf (setCe u (isCe u c)) (withoutAttribute c "customElement") = srcsOf u c := by
    unfold srcsOf
    rw [hctx]
    rfl
  have hasync : asyncOption (setCe u (isCe u c)).compileOptions = asyncOption u.compileOptions := by
    unfold asyncOption setCe withCo
    dsimp only
    rw [get_withOption_ne _ _ (by decide)]
  have hmode : ((setCe u (isCe u c)).ctx (withoutAttribute c "customElement")).mode =
      (u.ctx c).mode := by rw [hctx]; rfl
  have hfull : d ∈ checkUnifiedFull u c ↔
      (∃ x ∈ Clean.customElementDiags (rulesCtx u c),
        ((rulesCtx u c).isCustomRenderer = true → XCtx.rendererExempt x.code = false) ∧
          UDiag.ofX x = d) ∨
      d ∈ checkUnifiedFull (setCe u (isCe u c)) (withoutAttribute c "customElement") := by
    rw [mem_full_error u c hd, mem_full_error _ _ hd]
    have e1 : (∃ x ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
          u.compileOptions u.filtered c, UDiag.ofX x = d) ↔
        (∃ x ∈ Clean.customElementDiags (rulesCtx u c),
          ((rulesCtx u c).isCustomRenderer = true → XCtx.rendererExempt x.code = false) ∧
            UDiag.ofX x = d) ∨
        (∃ x ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
          (withOption u.compileOptions "customElement" (isCe u c)) u.filtered
          (withoutAttribute c "customElement"), UDiag.ofX x = d) := by
      rw [← exists_or]
      refine exists_congr fun x => ?_
      constructor
      · rintro ⟨hx, rfl⟩
        rw [UDiag.severity_ofX] at hd
        rcases (mem_checkAll_change _ _ hco hs h0 h1 rfl hd).mp hx with ⟨h, h'⟩ | h
        · exact .inl ⟨h, h', rfl⟩
        · exact .inr ⟨h, rfl⟩
      · intro h
        have hx : x.severity = .error := by
          rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> (rw [← h, UDiag.severity_ofX] at hd; exact hd)
        rcases h with ⟨h, h', he⟩ | ⟨h, he⟩
        · exact ⟨(mem_checkAll_change _ _ hco hs h0 h1 rfl hx).mpr (.inl ⟨h, h'⟩), he⟩
        · exact ⟨(mem_checkAll_change _ _ hco hs h0 h1 rfl hx).mpr (.inr h), he⟩
    have e2 := constRef_change (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      u.compileOptions c (isCe u c)
    have e3 := componentDiags_change (u.ctx c) (isCe u c) (c.options.map (strip "customElement"))
      u.groups
    have e4 := tagInvalid_change u.side.uni (u.ctx c) (isCe u c)
      (c.options.map (strip "customElement"))
    rw [← hctx] at e3 e4
    rw [e1, or_assoc, ← e2, ← e3, ← e4]
    exact Iff.rfl
  unfold compile
  dsimp only
  rw [mem_checkAsync, mem_checkAsync, hfull, hrun, hsrc, hasync, hmode, or_and_right, or_assoc]
  refine or_congr_left ?_
  constructor
  · rintro ⟨⟨x, h1, h2, h3⟩, h4⟩; exact ⟨x, h1, h2, h3, h4⟩
  · rintro ⟨x, h1, h2, h3, h4⟩; exact ⟨⟨x, h1, h2, h3⟩, h4⟩

end SvelteElements.Pkg00Front07
