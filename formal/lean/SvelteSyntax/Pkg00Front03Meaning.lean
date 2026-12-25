/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: **two components with the same skeleton have
  the same abstract syntax up to positions** (notation.ws.optional,
  notation.tests.whitespace-insignificant).
-/
import SvelteSyntax.Pkg00Front03Nodes

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- The static attributes of a `script` or `style` element (sec-script-element). -/
theorem statics_rel (E : Inputs C₁ X₁ C₂ X₂) {cs₁ cs₂ : Forest}
    (hk : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (o₁ : ∀ c ∈ cs₁, Ok c) (o₂ : ∀ c ∈ cs₂, Ok c) :
    ((picks [.nt NT.ComponentStaticAttribute] cs₁).filterMap fun c =>
        staticAttr C₁ c.1 (o₁ c.1 c.2.1)).map eStatic =
      ((picks [.nt NT.ComponentStaticAttribute] cs₂).filterMap fun c =>
        staticAttr C₂ c.1 (o₂ c.1 c.2.1)).map eStatic :=
  filterMap_rel (R := fun a b => H C₁.S X₁ C₂.S X₂ a.1 b.1)
    (fun a b h => staticAttr_rel E h (o₁ a.1 a.2.1) (o₂ b.1 b.2.1)) (picks_rel _ hk)

/-- **A `script` element is the same up to positions** (sec-script-element, sec-script-content). -/
theorem script_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : t₁.label = .nt NT.ScriptElement) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eScript (script C₁ t₁ h₁) = eScript (script C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ :=
    h.node E (ls := [.nt NT.ScriptElement]) (by rw [hl]; decide) (by simp)
  have hn : n = NT.ScriptElement := by simpa using hn
  subst hn
  have ha := statics_rel E hk (fun c hc => child_ok h₁ hc) (fun c hc => child_ok h₂ hc)
  have hp := needExt_rel E h₁ h₂ .program (by decide) hk .program
  simp only [script, dite_true, eScript, ha, hp, E.topLevel _ _ hp]

/-- **A `style` element is the same up to positions** (sec-style-element). -/
theorem style_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : t₁.label = .nt NT.StyleElement) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eStyle (style C₁ t₁ h₁) = eStyle (style C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ :=
    h.node E (ls := [.nt NT.StyleElement]) (by rw [hl]; decide) (by simp)
  have hn : n = NT.StyleElement := by simpa using hn
  subst hn
  have ha := statics_rel E hk (fun c hc => child_ok h₁ hc) (fun c hc => child_ok h₂ hc)
  simp only [style, dite_true, eStyle, ha]

/-- Whether a node is a `<svelte:options>` element does not depend on positions
    (sec-svelte-options-syntax). -/
theorem isOptions_eNode (n : Node) : isOptions (eNode n) = isOptions n := by
  cases n with
  | element e => obtain ⟨⟩ := e; simp [eNode, eElement, isOptions]
  | _ => simp [eNode, isOptions]

/-- The `<svelte:options>` elements of a list of nodes (sec-svelte-options-syntax). -/
def optionsOf (ns : List Node) : List Element :=
  ns.filterMap fun | .element e => if e.form == .options then some e else none
                   | _ => none

/-- `optionsOf` without positions (sec-svelte-options-syntax). -/
theorem optionsOf_map (ns : List Node) :
    (optionsOf ns).map eElement = optionsOf (ns.map eNode) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | element e =>
      obtain ⟨form, _, _, _, _, _, _⟩ := e
      simp only [optionsOf, List.map_cons, List.filterMap_cons, eNode, eElement] at ih ⊢
      cases (form == ElementForm.options) <;> simp_all [eElement]
    | _ => simp only [optionsOf, List.map_cons, List.filterMap_cons, eNode] at ih ⊢; exact ih

/-- The fragment without the options (sec-component-structure), without positions. -/
theorem template_map (ns : List Node) :
    (ns.filter (!isOptions ·)).map eNode = (ns.map eNode).filter (!isOptions ·) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.filter_cons, isOptions_eNode]
    split <;> simp [ih]

/-- **The abstract syntax of a component is the same up to positions** (sec-component-structure). -/
theorem component_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (h₁ : Ok t₁) (h₂ : Ok t₂) : erase (component C₁ t₁ h₁) = erase (component C₂ t₂ h₂) := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
    have hp := picks_rel [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] hk
    have hs := filterMap_rel (f := fun c : {c // c ∈ hideL c₁ ∧ _} =>
        if c.1.label = .nt NT.ScriptElement then some (script C₁ c.1 (child_ok h₁ c.2.1)) else none)
      (g := fun c : {c // c ∈ hideL c₂ ∧ _} =>
        if c.1.label = .nt NT.ScriptElement then some (script C₂ c.1 (child_ok h₂ c.2.1)) else none)
      (e := eScript) (by
        intro a b hab
        by_cases hl : a.1.label = .nt NT.ScriptElement
        · rw [ite_eq_left hl, ite_eq_left (hab.label_eq ▸ hl)]
          simp only [Option.map_some, script_rel E hab hl _ (child_ok h₂ b.2.1)]
        · rw [ite_eq_right hl, ite_eq_right (hab.label_eq ▸ hl)]) hp
    have hy := filterMap_rel (f := fun c : {c // c ∈ hideL c₁ ∧ _} =>
        if c.1.label = .nt NT.StyleElement then some (style C₁ c.1 (child_ok h₁ c.2.1)) else none)
      (g := fun c : {c // c ∈ hideL c₂ ∧ _} =>
        if c.1.label = .nt NT.StyleElement then some (style C₂ c.1 (child_ok h₂ c.2.1)) else none)
      (e := eStyle) (by
        intro a b hab
        by_cases hl : a.1.label = .nt NT.StyleElement
        · rw [ite_eq_left hl, ite_eq_left (hab.label_eq ▸ hl)]
          simp only [Option.map_some, style_rel E hab hl _ (child_ok h₂ b.2.1)]
        · rw [ite_eq_right hl, ite_eq_right (hab.label_eq ▸ hl)]) hp
    have hn := filterMap_rel (f := fun c : {c // c ∈ hideL c₁ ∧ _} =>
        if c.1.label = .nt NT.Node then some (node C₁ c.1 (child_ok h₁ c.2.1)) else none)
      (g := fun c : {c // c ∈ hideL c₂ ∧ _} =>
        if c.1.label = .nt NT.Node then some (node C₂ c.1 (child_ok h₂ c.2.1)) else none)
      (e := eNode) (by
        intro a b hab
        by_cases hl : a.1.label = .nt NT.Node
        · rw [ite_eq_left hl, ite_eq_left (hab.label_eq ▸ hl)]
          simp only [Option.map_some, node_rel E (nodes_rel E _) (Nat.le_refl _) hab
            (by rw [hl]; decide) _ (child_ok h₂ b.2.1)]
        · rw [ite_eq_right hl, ite_eq_right (hab.label_eq ▸ hl)]) hp
    simp only [component, erase, E.ts, hs, hy, Component.mk.injEq, true_and]
    constructor
    · show (optionsOf _).map eElement = (optionsOf _).map eElement
      rw [optionsOf_map, optionsOf_map, hn]
    · rw [eNodes_map, eNodes_map, template_map, template_map, hn]
  · simp only [component, erase, E.ts]

/-- **Two components with the same skeleton have the same meaning** (notation.ws.optional: "their
    presence and number do not change the meaning of the construct"): if two source texts differ
    only in the white space that `_` and `__` match, the construction gives both an abstract
    syntax, and the two are equal up to positions. -/
theorem same_meaning (E : Inputs C₁ X₁ C₂ X₂) (h : SameUpToWs C₁.S X₁ C₂.S X₂) :
    ∃ c₁ c₂, construct C₁ X₁ = some c₁ ∧ construct C₂ X₂ = some c₂ ∧ erase c₁ = erase c₂ := by
  obtain ⟨its, ⟨Γ₁, ts₁, m₁, e₁⟩, ⟨Γ₂, ts₂, m₂, e₂⟩⟩ := h
  have one : ∀ {C : Ctx} {X : Ext} {Γ : Env} {ts : Forest}, ExtSound External.mayBeEmpty C.S X →
      MatchT visible C.S X (.ref goal) 0 [] (some (C.S.size, Γ, ts)) →
      ∃ c t, ∃ h : Ok t, construct C X = some c ∧ c = component C t h ∧ hideL ts = [t] := by
    intro C X Γ ts hX hm
    have hg := hide_match hm
    obtain ⟨c, hc⟩ := construct_total C X hX hg.toMatch
    obtain ⟨fs, hf, hb⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨Δ, hI⟩ := forestOf_some (len := C.S.size) hf
    have := (interp_sound hI).det hg
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨-, -, rfl⟩ := this
    unfold build at hb
    split at hb
    · rename_i t ht
      split at hb
      · rename_i hok
        cases hb
        exact ⟨_, t, hok, hc, rfl, ht⟩
      · cases hb
    · cases hb
  obtain ⟨c₁, t₁, o₁, k₁, rfl, f₁⟩ := one E.ext₁ m₁
  obtain ⟨c₂, t₂, o₂, k₂, rfl, f₂⟩ := one E.ext₂ m₂
  refine ⟨_, _, k₁, k₂, component_rel E ?_ o₁ o₂⟩
  have d₁ := der_of_match E.ext₁ m₁ (Nat.zero_le _) rfl
  have d₂ := der_of_match E.ext₂ m₂ (Nat.zero_le _) rfl
  have := kids_rel d₁ d₂ (e₁.trans e₂.symm)
  rw [f₁, f₂] at this
  cases this with
  | cons h _ => exact h

end

end SvelteSyntax.Pkg00Front03
