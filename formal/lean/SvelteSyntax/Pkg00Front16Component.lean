/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **the positions of two components that differ only
  in the white space that `_` and `__` match** (sec-component-structure,
  notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front16Sheet
import SvelteSyntax.Pkg00Front03Meaning

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03 Full

/-- A component with other positions, without its source text (sec-component-structure). -/
def gComponent (m : Pm) (c : Component) : Component :=
  { source := "", ts := c.ts, scripts := c.scripts.map (gScript m), styles := c.styles.map (nStyle m),
    options := c.options.map (gElement m), fragment := gNodes m c.fragment }

theorem gElement_comp' (m k : Pm) : gElement m ∘ gElement k = gElement (m.comp k) :=
  funext (gElement_comp m k)

theorem gTopLevel_im {m k : Pm} (hs : m.st = k.st) (he : m.en = k.en) (i : TopLevelItem) :
    gTopLevel m i = gTopLevel k i := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨a', b', c'⟩ := k
  cases hs; cases he; rfl

theorem gComponent_comp (m k : Pm) (c : Component) :
    gComponent m (gComponent k c) = gComponent (m.comp k) c := by
  simp only [gComponent, List.map_map, gScript_comp, gElement_comp', gNodes_comp]
  congr 1
  exact List.map_congr_left fun s _ => nStyle_comp m k s

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext} {F₁ F₂ : List Tk} {m₁ m₂ : Pm} {p : Nat}

/-- The static attributes of a `script` or `style` element (sec-script-element). -/
theorem statics_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {cs₁ cs₂ : Forest}
    (hp : (stT p (.nt NT.ComponentStaticAttribute) && enT p (.nt NT.ComponentStaticAttribute)) = true)
    (hk : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) cs₁ cs₂) (o₁ : ∀ c ∈ cs₁, Ok c) (o₂ : ∀ c ∈ cs₂, Ok c) :
    ((picks [.nt NT.ComponentStaticAttribute] cs₁).filterMap fun c =>
        staticAttr C₁ c.1 (o₁ c.1 c.2.1)).map (gStatic m₁) =
      ((picks [.nt NT.ComponentStaticAttribute] cs₂).filterMap fun c =>
        staticAttr C₂ c.1 (o₂ c.1 c.2.1)).map (gStatic m₂) :=
  filterMap_g (fun a b h => staticAttr_g E h a.2.2 hp (o₁ a.1 a.2.1) (o₂ b.1 b.2.1)) (picksK _ hk)

/-- **The statements of a script with their positions** (sec-script-content). -/
theorem topLevel_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : [Label.ext .program].contains t₁.label = true)
    (hp : (pvT p (.ext .program) && nxT p (.ext .program)) = true) :
    gJs m₁ (C₁.jsOf .program t₁) = gJs m₂ (C₂.jsOf .program t₂) ∧
      (C₁.topLevel (C₁.jsOf .program t₁)).map (gTopLevel m₁) =
        (C₂.topLevel (C₂.jsOf .program t₂)).map (gTopLevel m₂) := by
  have hlab : t₁.label = .ext .program := by simpa using hl
  rw [Bool.and_eq_true] at hp
  have hso : solidLabel t₁.label = true := by rw [hlab]; rfl
  have hT := h.h.text E.toInputs (fun n hn => by rw [hlab] at hn; cases hn)
  have hlen := len_eq hT.text hT.in₁ hT.in₂
  have l₁ := hT.le₁
  have l₂ := hT.le₂
  have js : ∀ (C : Ctx) (t : PNode), C.jsOf .program t = ⟨.program, ⟨t.start, t.stop⟩, C.str t.start t.stop⟩ :=
    fun _ _ => rfl
  have ht : C₁.str t₁.start t₁.stop = C₂.str t₂.start t₂.stop := congrArg cpsToString hT.text
  have s : ∀ k, k ≤ t₁.stop - t₁.start → m₁.st (t₁.start + k) = m₂.st (t₂.start + k) := fun k hk =>
    E.agree.st _ _ (h.char_s E hso (by
      rcases Nat.lt_or_ge (t₁.start + k) t₁.stop with h | h
      · exact .inl h
      · exact .inr ⟨by omega, by rw [hlab]; exact hp.2⟩))
  have e : ∀ k, k ≤ t₁.stop - t₁.start → m₁.en (t₁.start + k) = m₂.en (t₂.start + k) := fun k hk =>
    E.agree.en _ _ (h.char_e E hso (by omega) (.inr (by rw [hlab]; exact hp.1)))
  constructor
  · have s0 := s 0 (Nat.zero_le _)
    have e0 := e (t₁.stop - t₁.start) (Nat.le_refl _)
    rw [show t₁.start + (t₁.stop - t₁.start) = t₁.stop by omega,
      show t₂.start + (t₁.stop - t₁.start) = t₂.stop by omega] at e0
    simp only [Nat.add_zero] at s0
    simp only [js, gJs, gSpan, s0, e0, ht]
  · obtain ⟨T, hin, a₁, a₂⟩ := E.top
    rw [a₁, a₂, js, js]
    simp only [List.map_map, gTopLevel_comp, ht]
    have hlt : (C₂.str t₂.start t₂.stop).length = t₁.stop - t₁.start := by rw [str_len C₂ hT.in₂]; omega
    refine List.map_congr_left fun i hi => ?_
    have hc := hin _ i hi
    rw [hlt] at hc
    rw [← hc]
    show (gTopLevel _ ∘ gTopLevel _) i = (gTopLevel _ ∘ gTopLevel _) i
    rw [gTopLevel_comp, gTopLevel_comp]
    exact gTopLevel_im (funext fun q => s _ (Nat.min_le_right _ _)) (funext fun q => e _ (Nat.min_le_right _ _)) i

/-- **A `script` element with its positions** (sec-script-element, sec-script-content). -/
theorem script_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : t₁.label = .nt NT.ScriptElement) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    gScript m₁ (script C₁ t₁ h₁) = gScript m₂ (script C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ :=
    h.node E (ls := [.nt NT.ScriptElement]) (by rw [hl]; decide) (by simp)
  have hn : n = NT.ScriptElement := by simpa using hn
  subst hn
  have ha := statics_g E (by decide +kernel) hk (fun c hc => child_ok h₁ hc) (fun c hc => child_ok h₂ hc)
  obtain ⟨hp, ht⟩ := topLevel_g E (needK h₁ h₂ [.ext .program] (by decide) hk)
    (need h₁ [.ext .program] (by decide)).2.2 (by decide +kernel)
  simp only [script, dite_true, gScript, ha, hp, ht, hN.sp E (by decide +kernel)]

/-- **A `style` element with its positions** (sec-style-element), before its style sheet. -/
theorem style_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode} (h : K C₁.S X₁ C₂.S X₂ F₁ F₂ p t₁ t₂)
    (hl : t₁.label = .nt NT.StyleElement) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    nStyle m₁ (style C₁ t₁ h₁) = nStyle m₂ (style C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ :=
    h.node E (ls := [.nt NT.StyleElement]) (by rw [hl]; decide) (by simp)
  have hn : n = NT.StyleElement := by simpa using hn
  subst hn
  have ha := statics_g E (by decide +kernel) hk (fun c hc => child_ok h₁ hc) (fun c hc => child_ok h₂ hc)
  simp only [style, dite_true, nStyle, ha, hN.sp E (by decide +kernel), nSheet, nNodes]

/-- **The style sheets with their positions** (sec-style-sheet-abstract-syntax). -/
theorem sheets_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {t₁ t₂ : PNode}
    (hk : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ p) t₁.children t₂.children) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    (sheetsOf C₁ t₁).map (nSheet m₁) = (sheetsOf C₂ t₂).map (nSheet m₂) := by
  unfold sheetsOf
  rw [List.map_map, List.map_map]
  have ok : ∀ {t c : PNode}, OkC t → c ∈ t.children → OkC c := by
    intro t c h hc
    cases t with
    | ext => cases hc
    | node => exact child_okC h hc
  have := (picksK [.nt NT.StyleElement] hk).map (R' := Eq)
    (f := fun s => (nSheet m₁ (match pick? [.nt NT.Css] s.1.children with
      | some css => if h : complete cssReqs css.1 = true then sheetOf C₁ css.1 h
        else { children := [], span := spanOf css.1 }
      | none => { children := [], span := spanOf s.1 })))
    (g := fun s => (nSheet m₂ (match pick? [.nt NT.Css] s.1.children with
      | some css => if h : complete cssReqs css.1 = true then sheetOf C₂ css.1 h
        else { children := [], span := spanOf css.1 }
      | none => { children := [], span := spanOf s.1 }))) (by
    intro a b hab
    rcases pickqK [.nt NT.Css] (hab.children E a.2.2) with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
    · rw [g1, g2]; rfl
    · rw [g1, g2]
      have o₁ : OkC r₁.1 := ok (ok h₁ a.2.1) r₁.2.1
      have o₂ : OkC r₂.1 := ok (ok h₂ b.2.1) r₂.2.1
      dsimp only
      rw [dite_eq_left o₁, dite_eq_left o₂]
      exact sheet_g E g3 o₁ o₂)
  have := this.map_eq (f := id) (g := id) (fun _ _ h => h)
  rw [List.map_id, List.map_id] at this
  exact this

theorem isOptions_gNode (m : Pm) (n : Node) : isOptions (gNode m n) = isOptions n := by
  cases n with
  | element e => obtain ⟨⟩ := e; simp [gNode, gElement, isOptions]
  | _ => simp [gNode, isOptions]

theorem optionsOf_gmap (m : Pm) (ns : List Node) :
    (optionsOf ns).map (gElement m) = optionsOf (ns.map (gNode m)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | element e =>
      obtain ⟨form, _, _, _, _, _, _⟩ := e
      simp only [optionsOf, List.map_cons, List.filterMap_cons, gNode, gElement] at ih ⊢
      cases (form == ElementForm.options) <;> simp_all [gElement]
    | _ => simp only [optionsOf, List.map_cons, List.filterMap_cons, gNode] at ih ⊢; exact ih

theorem template_gmap (m : Pm) (ns : List Node) :
    (ns.filter (!isOptions ·)).map (gNode m) = (ns.map (gNode m)).filter (!isOptions ·) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.filter_cons, isOptions_gNode]
    split <;> simp [ih]

/-- **The abstract syntax of a component with its positions** (sec-component-structure), before its style
    sheets. -/
theorem component_g (E : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (hk : All₂ (K C₁.S X₁ C₂.S X₂ F₁ F₂ n) (hideL c₁) (hideL c₂))
    (h₁ : Ok (.node n i₁ j₁ (hideL c₁))) (h₂ : Ok (.node n i₂ j₂ (hideL c₂))) :
    gComponent m₁ (component C₁ _ h₁) = gComponent m₂ (component C₂ _ h₂) := by
  have hp := picksK [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] hk
  have hs := filterMap_g (f := fun c : {c // c ∈ hideL c₁ ∧ _} =>
      if c.1.label = .nt NT.ScriptElement then some (script C₁ c.1 (child_ok h₁ c.2.1)) else none)
    (g := fun c : {c // c ∈ hideL c₂ ∧ _} =>
      if c.1.label = .nt NT.ScriptElement then some (script C₂ c.1 (child_ok h₂ c.2.1)) else none)
    (e := gScript m₁) (e' := gScript m₂) (by
      intro a b hab
      by_cases hl : a.1.label = .nt NT.ScriptElement
      · rw [ite_eq_left hl, ite_eq_left (hab.h.label_eq ▸ hl)]
        simp only [Option.map_some, script_g E hab hl _ (child_ok h₂ b.2.1)]
      · rw [ite_eq_right hl, ite_eq_right (hab.h.label_eq ▸ hl), Option.map_none, Option.map_none]) hp
  have hy := filterMap_g (f := fun c : {c // c ∈ hideL c₁ ∧ _} =>
      if c.1.label = .nt NT.StyleElement then some (style C₁ c.1 (child_ok h₁ c.2.1)) else none)
    (g := fun c : {c // c ∈ hideL c₂ ∧ _} =>
      if c.1.label = .nt NT.StyleElement then some (style C₂ c.1 (child_ok h₂ c.2.1)) else none)
    (e := nStyle m₁) (e' := nStyle m₂) (by
      intro a b hab
      by_cases hl : a.1.label = .nt NT.StyleElement
      · rw [ite_eq_left hl, ite_eq_left (hab.h.label_eq ▸ hl)]
        simp only [Option.map_some, style_g E hab hl _ (child_ok h₂ b.2.1)]
      · rw [ite_eq_right hl, ite_eq_right (hab.h.label_eq ▸ hl), Option.map_none, Option.map_none]) hp
  have hn := filterMap_g (f := fun c : {c // c ∈ hideL c₁ ∧ _} =>
      if c.1.label = .nt NT.Node then some (node C₁ c.1 (child_ok h₁ c.2.1)) else none)
    (g := fun c : {c // c ∈ hideL c₂ ∧ _} =>
      if c.1.label = .nt NT.Node then some (node C₂ c.1 (child_ok h₂ c.2.1)) else none)
    (e := gNode m₁) (e' := gNode m₂) (by
      intro a b hab
      by_cases hl : a.1.label = .nt NT.Node
      · rw [ite_eq_left hl, ite_eq_left (hab.h.label_eq ▸ hl)]
        simp only [Option.map_some, node_g E (nodes_g E _) (Nat.le_refl _) hab
          (by rw [hl]; decide) _ (child_ok h₂ b.2.1)]
      · rw [ite_eq_right hl, ite_eq_right (hab.h.label_eq ▸ hl), Option.map_none, Option.map_none]) hp
  simp only [component, gComponent, E.ts, hs, hy, Component.mk.injEq, true_and]
  constructor
  · show (optionsOf _).map (gElement m₁) = (optionsOf _).map (gElement m₂)
    rw [optionsOf_gmap, optionsOf_gmap, hn]
  · rw [gNodes_map, gNodes_map, template_gmap, template_gmap, hn]

/-! ## The whole source text -/

/-- What the theorems compare, without the positions (sec-grammar-notation-abstract-syntax). -/
structure Env2 (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) : Prop extends Inputs C₁ X₁ C₂ X₂ where
  vis₁ : Visible C₁.S X₁
  vis₂ : Visible C₂.S X₂
  top : ∃ T, TopIn T ∧ TopAt T C₁ ∧ TopAt T C₂
  par₁ : ∀ a b, X₁ .snippetParameters a = some b → C₁.S[a]? = some 60 →
    C₁.skipWs (angleClose C₁.S a + 1) < b
  par₂ : ∀ a b, X₂ .snippetParameters a = some b → C₂.S[a]? = some 60 →
    C₂.skipWs (angleClose C₂.S a + 1) < b

theorem Env2.toIn (E : Env2 C₁ X₁ C₂ X₂) (h : Agree F₁ F₂ m₁ m₂)
    (hi : ∀ p₁ p₂, EAt F₁ F₂ p₁ p₂ → Rst C₁.S C₂.S True p₁ p₂ → m₁.im p₁ = m₂.im p₂) : In C₁ X₁ C₂ X₂ F₁ F₂ m₁ m₂ :=
  { E with agree := h, imp := hi }

/-- One text against itself (notation.tests.whitespace-insignificant). -/
theorem Env2.self (E : Env2 C₁ X₁ C₂ X₂) : Env2 C₁ X₁ C₁ X₁ where
  ts := rfl
  refs := rfl
  ext₁ := E.ext₁
  ext₂ := E.ext₁
  topLevel := by
    obtain ⟨T, -, h, -⟩ := E.top
    intro a b hab
    have ht : a.text = b.text := by simpa [eJs] using congrArg Js.text hab
    rw [h a, h b, ht]
    have : ∀ (m : Pm) (i : TopLevelItem), eTopLevel (gTopLevel m i) = eTopLevel i := by
      intro m i
      have hd : ∀ d, eDeclarator (gDeclarator m d) = eDeclarator d := by
        intro d; simp [eDeclarator, gDeclarator, gJs, eJs, gIdent, eIdent, Function.comp_def]
        cases d.init <;> rfl
      have him : ∀ s, eImport (gImport m s) = eImport s := by intro s; cases s <;> rfl
      cases i <;> simp [gTopLevel, eTopLevel, gJs, eJs, gIdent, eIdent, Function.comp_def, hd, gExport, him]
    simp only [List.map_map, Function.comp_def, this]
  snippet₁ := E.snippet₁
  snippet₂ := E.snippet₁
  vis₁ := E.vis₁
  vis₂ := E.vis₁
  top := by obtain ⟨T, h1, h2, -⟩ := E.top; exact ⟨T, h1, h2, h2⟩
  par₁ := E.par₁
  par₂ := E.par₁

/-- The two texts in the other order (notation.tests.whitespace-insignificant). -/
theorem Env2.symm (E : Env2 C₁ X₁ C₂ X₂) : Env2 C₂ X₂ C₁ X₁ where
  ts := E.ts.symm
  refs := E.refs.symm
  ext₁ := E.ext₂
  ext₂ := E.ext₁
  topLevel := fun a b h => (E.topLevel b a h.symm).symm
  snippet₁ := E.snippet₂
  snippet₂ := E.snippet₁
  vis₁ := E.vis₂
  vis₂ := E.vis₁
  top := by obtain ⟨T, h1, h2, h3⟩ := E.top; exact ⟨T, h1, h3, h2⟩
  par₁ := E.par₂
  par₂ := E.par₁

/-- The styles with their sheets (sec-style-element). -/
theorem zip_g (m : Pm) (ss : List Style) (sh : List StyleSheet) :
    ((ss.zip sh).map fun (s, h) => { s with sheet := h }).map (nStyle m) =
      ((ss.map (nStyle m)).zip (sh.map (nSheet m))).map fun (s, h) => { s with sheet := h } := by
  induction ss generalizing sh with
  | nil => rfl
  | cons s ss ih =>
    cases sh with
    | nil => rfl
    | cons h sh => simp only [List.zip_cons_cons, List.map_cons, ih]; rfl

/-- The forest that `constructFull` uses is that of the match with all nonterminals
    (sec-grammar-notation-goal). -/
theorem forest_of {C : Ctx} {X : Ext} (hX : ExtSound External.mayBeEmpty C.S X) {Γ : Env} {ts : Forest}
    (hm : MatchT visible C.S X (.ref goal) 0 [] (some (C.S.size, Γ, ts))) :
    parseForest C.S X = some (hideL ts) := by
  have hg := hide_match hm
  obtain ⟨c, hc⟩ := construct_total C X hX hg.toMatch
  obtain ⟨fs, hf, hb⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨Δ, hI⟩ := forestOf_some (len := C.S.size) hf
  have := (interp_sound hI).det hg
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  rw [← this.2.2]; exact hf

/-- **Two components that differ only in the white space that `_` and `__` match have the same abstract
    syntax with corresponding positions** (notation.tests.whitespace-insignificant). -/
theorem construct_g (E : Env2 C₁ X₁ C₂ X₂) {Γ₁ Γ₂ : Env} {ts₁ ts₂ : Forest}
    (h₁ : MatchT visible C₁.S X₁ (.ref goal) 0 [] (some (C₁.S.size, Γ₁, ts₁)))
    (h₂ : MatchT visible C₂.S X₂ (.ref goal) 0 [] (some (C₂.S.size, Γ₂, ts₂)))
    (hi : items C₁.S 0 C₁.S.size ts₁ = items C₂.S 0 C₂.S.size ts₂)
    (ha : Agree (flatL 0 C₁.S.size ts₁) (flatL 0 C₂.S.size ts₂) m₁ m₂)
    (him : ∀ p₁ p₂, EAt (flatL 0 C₁.S.size ts₁) (flatL 0 C₂.S.size ts₂) p₁ p₂ → Rst C₁.S C₂.S True p₁ p₂ →
      m₁.im p₁ = m₂.im p₂) {c₁ c₂ : Component}
    (k₁ : constructFull C₁ X₁ = some c₁) (k₂ : constructFull C₂ X₂ = some c₂) :
    gComponent m₁ c₁ = gComponent m₂ c₂ := by
  obtain ⟨b₁, Δ₁, cs₁, hb₁, rfl, -, n₁⟩ := visible_ref h₁
  obtain ⟨b₂, Δ₂, cs₂, hb₂, rfl, -, n₂⟩ := visible_ref h₂
  have hw : ¬ (goal = NT.OptionalWhiteSpace ∨ goal = NT.RequiredWhiteSpace) := by decide
  have D₁ := der_of_match E.ext₁ h₁ (Nat.zero_le _) rfl
  have D₂ := der_of_match E.ext₂ h₂ (Nat.zero_le _) rfl
  have hi' : items C₁.S 0 C₁.S.size cs₁ = items C₂.S 0 C₂.S.size cs₂ := by
    have sl : ∀ (S : Array Nat) (a : Nat), slice S a a = [] := by
      intro S a; apply List.ext_getElem?; intro k; rw [slice_get, ite_eq_right (by omega)]; rfl
    simpa [items, itemT, hw, PNode.start, PNode.stop, sl] using hi
  have hf : ∀ (n : Nat) (cs : Forest), flatL 0 n [.node goal 0 n cs] = flatL 0 n cs := by
    intro n cs
    simp [flatL, flatT, hw, PNode.start, PNode.stop, ch]
  rw [hf, hf] at ha him
  have hQ : Q C₁.S X₁ C₂.S X₂ (flatL 0 C₁.S.size cs₁) (flatL 0 C₂.S.size cs₂) goal 0 C₁.S.size cs₁ 0 C₂.S.size cs₂ := by
    have e0 : ∀ S : Array Nat, Real (slice S S.size S.size) [] := fun S => slice_self S _
    refine ⟨⟨[], fun _ => ⟨by simp, fun _ h => nomatch h⟩, e0 _, e0 _⟩, ⟨D₁.1, D₂.1, hi'⟩, [], [], [], [],
      ⟨by simp, by simp, rfl, ?_, rfl, rfl, rfl⟩⟩
    obtain ⟨⟨⟨-, z1, _, _, _, _, m1⟩, d1⟩, -⟩ := D₁
    obtain ⟨⟨⟨-, z2, _, _, _, _, m2⟩, d2⟩, -⟩ := D₂
    rw [sh_flatL E.ext₁ d1 (tiled_of_match visible_hidden E.ext₁ m1 rfl) z1,
      sh_flatL E.ext₂ d2 (tiled_of_match visible_hidden E.ext₂ m2 rfl) z2, hi']
  have hk := hQ.kids E.ext₁ E.ext₂
  have f₁ := forest_of E.ext₁ h₁
  have f₂ := forest_of E.ext₂ h₂
  have o₁ := parseForest_cssComplete _ _ f₁
  have o₂ := parseForest_cssComplete _ _ f₂
  have hh : ∀ {S : Array Nat} {X : Ext} (n : Nat) (cs : Forest), DerL S X [.node goal 0 n cs] →
      hideL [.node goal 0 n cs] = [.node goal 0 n (hideL cs)] := by
    intro S X n cs D
    have hr : isRun (.node goal 0 n cs) = false := by
      show (goal == NT.OptionalWhiteSpace || goal == NT.RequiredWhiteSpace) = false
      decide
    rw [hideL_filter D]
    simp only [List.filter_cons, hr, Bool.not_false, ite_true, List.filter_nil, List.map_cons, List.map_nil, hid]
  rw [hh _ _ D₁] at f₁ o₁
  rw [hh _ _ D₂] at f₂ o₂
  have one : ∀ {t : PNode}, completeL cssReqs [t] = true → OkC t := by
    intro t h; simpa [completeL] using h
  have E'' := E.toIn ha him
  have hs := sheets_g E'' (t₁ := .node goal 0 C₁.S.size (hideL cs₁)) (t₂ := .node goal 0 C₂.S.size (hideL cs₂)) hk
    (one o₁) (one o₂)
  unfold constructFull at k₁ k₂
  rw [f₁] at k₁
  rw [f₂] at k₂
  obtain ⟨d₁, kd₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
  obtain ⟨d₂, kd₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
  unfold build at kd₁ kd₂
  dsimp only at kd₁ kd₂
  split at kd₁
  · split at kd₂
    · rename_i a₁ a₂
      have kd₁ := Option.some.inj kd₁
      have kd₂ := Option.some.inj kd₂
      subst kd₁; subst kd₂
      have hc := component_g E'' hk a₁ a₂
      simp only [gComponent, Component.mk.injEq] at hc ⊢
      refine ⟨trivial, hc.2.1, hc.2.2.1, ?_, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
      rw [zip_g, zip_g, hc.2.2.2.1, hs]
    · cases kd₂
  · cases kd₁

/-! ## The two maps of positions -/

/-- The positions of the common component: the number of code points outside of the runs
    (sec-white-space-syntax). -/
def toCommon (F : List Tk) : Pm := ⟨cst F, cst F, cst F⟩
/-- From the positions of the common component to those of a text (sec-white-space-syntax). -/
def fromCommon (F : List Tk) : Pm := ⟨est F, eed F, eed F⟩

theorem agree_common (F₁ F₂ : List Tk) : Agree F₁ F₂ ((fromCommon F₂).comp (toCommon F₁)) Pm.id :=
  ⟨fun _ _ h => h.eq, fun _ _ h => h.eq⟩

end

end SvelteSyntax.Pkg00Front16
