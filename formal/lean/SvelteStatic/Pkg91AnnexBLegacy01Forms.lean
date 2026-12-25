/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-01: the elements that legacy.on.syntax
  and legacy.let.early.placement list, one by one.

  `Bare` describes each listed element with nothing but the `this` attribute that
  `svelte:element` and `svelte:component` need. `bare_accepted` proves that the rules of the
  element accept it, so that `on_listed` and `let_listed` state the acceptance of a directive on
  each listed element without a hypothesis about the element.
-/
import SvelteStatic.Pkg91AnnexBLegacy01Accept

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore Pkg15Components02

/-- An attribute `this={expression}` (sec-svelte-element, sec-legacy-svelte-component). -/
def ThisAttr (a : Attribute) : Prop :=
  a.name = "this" ∧ ∃ f sp, a.value = .expression f false sp

/-- The listed elements without other attributes and without content, at a site where they are
    allowed: `svelte:window`, `svelte:document` and `svelte:body` at the top level, `svelte:self`
    in a block (legacy.svelte-self.early.placement). -/
inductive Bare : Site → Element → Prop where
  | regular {p : Site} {e : Element} : e.form = .regular → e.attributes = [] → e.children = [] →
      Bare p e
  | element {p : Site} {e : Element} {a : Attribute} : e.form = .special .element →
      e.attributes = [.attribute a] → ThisAttr a → e.children = [] → Bare p e
  | window {e : Element} : e.form = .special .window → e.attributes = [] → e.children = [] →
      Bare .top e
  | document {e : Element} : e.form = .special .document → e.attributes = [] → e.children = [] →
      Bare .top e
  | body {e : Element} : e.form = .special .body → e.attributes = [] → e.children = [] →
      Bare .top e
  | component {p : Site} {e : Element} : e.form = .component → PlainName (firstSegment e.name) →
      e.attributes = [] → e.children = [] → Bare p e
  | svelteComponent {p : Site} {e : Element} {a : Attribute} : e.form = .special .component →
      e.attributes = [.attribute a] → ThisAttr a → e.children = [] → Bare p e
  | self {t : Js} {b s : Span} {e : Element} : e.form = .special .self → e.attributes = [] →
      e.children = [] → Bare (.inIf t b s) e

theorem Bare.children {p : Site} {e : Element} (h : Bare p e) : e.children = [] := by
  cases h <;> assumption

theorem warn_severity {ign : List String} {code : Code} {sp : Span} {D : Diagnostic}
    (hc : ∀ s, (diag code s).severity = .warning) (h : D ∈ Ctx.warn ign code sp) :
    D.severity ≠ .error := by
  rw [mem_warn] at h
  rw [h.2, hc]; intro h; cases h

theorem form_eq (a b : ElementForm) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, form_beq, decide_eq_true_eq]
theorem root_eq : (FragKind.root == FragKind.root) = true := rfl
theorem if_eq : (BlockKind.if_ == BlockKind.if_) = true := rfl
theorem dups_nil : Ctx.legacyElementDiags.dups [] [] = [] := rfl

/-- The rules of the elements accept each listed element (sec-special-elements, sec-elements). -/
theorem bare_accepted {p : Site} {e : Element} (hb : Bare p e) : Accepted p e := by
  intro x v ign hk ha D hD
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  have htitle : Ctx.isTitleElement v.ancestors ⟨form, name, nsp, attrs, children, ending, sp⟩ = false := by
    rw [ha]; cases p <;> simp [Ctx.isTitleElement, Ctx.enclosing, Site.ancestors]
  unfold Ctx.elementDiags at hD
  dsimp only at hD
  rw [htitle] at hD
  cases hb with
  | regular h1 h2 h3 =>
    simp only at h1 h2 h3; subst h1 h2 h3
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne] at hD
    exact warn_severity (fun _ => rfl) hD.2.2
  | element h1 h2 h3 h4 =>
    simp only at h1 h2 h4; subst h1 h2 h4
    obtain ⟨h3, f, s, h5⟩ := h3
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, h3, h5, AttrValue.singleExpression?,
      Ctx.thisAttribute?, Ctx.isEventAttribute] at hD
  | window h1 h2 h3 | document h1 h2 h3 | body h1 h2 h3 =>
    simp only at h1 h2 h3; subst h1 h2 h3
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, hk, Site.kind, root_eq] at hD
  | component h1 h2 h3 h4 =>
    simp only at h1 h3 h4; subst h1 h3 h4
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, dups_nil] at hD
  | svelteComponent h1 h2 h3 h4 =>
    simp only at h1 h2 h4; subst h1 h2 h4
    obtain ⟨h3, f, s, h5⟩ := h3
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, dups_nil, h3, h5, AttrValue.singleExpression?,
      Ctx.thisAttribute?, Ctx.isEventAttribute] at hD
    exact warn_severity (fun _ => rfl) hD.2
  | self h1 h2 h3 =>
    simp only at h1 h2 h3; subst h1 h2 h3
    simp [Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, dups_nil, ha,
      Site.ancestors, if_eq] at hD
    exact warn_severity (fun _ => rfl) hD.2

/-! ## A directive on each listed element -/

/-- The attributes of a listed element are only `this` (or none). -/
theorem Bare.attributes {p : Site} {e : Element} (h : Bare p e) :
    e.attributes = [] ∨ ∃ a, e.attributes = [.attribute a] ∧ ThisAttr a := by
  cases h with
  | element _ h2 h3 => exact .inr ⟨_, h2, h3⟩
  | svelteComponent _ h2 h3 => exact .inr ⟨_, h2, h3⟩
  | _ => exact .inl (by assumption)

theorem Bare.name {p : Site} {e : Element} (h : Bare p e) (hf : e.form = .component) :
    PlainName (firstSegment e.name) := by
  cases h with
  | component _ h => exact h
  | _ h => first | (rename_i h1 _ _; rw [h1] at hf; cases hf) |
      (rename_i h1 _ _ _; rw [h1] at hf; cases hf) | (rw [h] at hf; cases hf)

/-- The two ways to write one directive next to the attributes of a listed element. -/
theorem Bare.split {p : Site} {e : Element} (h : Bare p e) {l r : List AttrItem}
    (hs : e.attributes = l ++ r) :
    (l = [] ∧ r = []) ∨ ∃ a, ThisAttr a ∧ ((l = [.attribute a] ∧ r = []) ∨ (l = [] ∧ r = [.attribute a])) := by
  rcases h.attributes with h | ⟨a, h, ha⟩
  · rw [h] at hs
    exact .inl (List.append_eq_nil_iff.mp hs.symm)
  · rw [h] at hs
    refine .inr ⟨a, ha, ?_⟩
    cases l with
    | nil => exact .inr ⟨rfl, hs.symm⟩
    | cons i l =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hs.2.symm
      exact .inl ⟨by rw [← hs.1, h1], h2⟩

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element} {l r : List AttrItem} {d : Directive}

theorem bare_plain (hb : Bare p e) (hs : e.attributes = l ++ r)
    (hk : d.kind = .on ∨ d.kind = .let_)
    (hx : ∀ i ∈ l ++ .directive d :: r, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js)
    (hl : Ctx.frameDuplicates (contentFrame st e.form [.directive d] []) = []) :
    PlainElement syn st (withItems e (l ++ .directive d :: r)) where
  children := hb.children
  items := by
    intro i hi
    change i ∈ l ++ .directive d :: r at hi
    rcases hb.split hs with ⟨rfl, rfl⟩ | ⟨a, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    · exact .inr ⟨d, hi, hk⟩
    · exact hi.elim (fun h => .inl ⟨a, h⟩) fun h => .inr ⟨d, h, hk⟩
    · exact hi.elim (fun h => .inr ⟨d, h, hk⟩) fun h => .inl ⟨a, h⟩
  exprs := hx
  name := hb.name
  lets := by
    have : ∀ k, letBindings st k (withItems e (l ++ .directive d :: r)).attributes =
        letBindings st k [.directive d] := by
      intro k
      change letBindings st k (l ++ .directive d :: r) = _
      rcases hb.split hs with ⟨rfl, rfl⟩ | ⟨a, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        simp [letBindings]
    unfold contentFrame plainFrame at hl ⊢
    rw [this, this]; exact hl
  attrs := by
    change Ctx.laterDuplicates ((l ++ .directive d :: r).filterMap Ctx.attrKey) = []
    have hd : Ctx.attrKey (.directive d) = none := by
      unfold Ctx.attrKey; dsimp only; rcases hk with hk | hk <;> rw [hk]
    rcases hb.split hs with ⟨rfl, rfl⟩ | ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [hd]; rfl
    all_goals
      have h := ha.1
      have : Ctx.attrKey (.attribute a) = none := by simp [Ctx.attrKey, h]
      simp [hd, this]; rfl

theorem bare_events (hb : Bare p e) (hs : e.attributes = l ++ r) : NoEvents (l ++ r) := by
  intro a ha
  rw [← hs] at ha
  rcases hb.attributes with h | ⟨a', h, h1, _⟩ <;> rw [h] at ha
  · cases ha
  · cases List.mem_singleton.mp ha
    have : ("this" : String).startsWith "on" = false := by decide +kernel
    simp [Ctx.isEventAttribute, h1, this]

theorem bare_with (hs : e.attributes = l ++ r) : withItems e (l ++ r) = e := by
  rw [← hs]; cases e; rfl

/-- **legacy.on.syntax, on each listed element**: a component whose template is one of the
    elements of the clause (`Bare`), with an `on:` directive whose handler is a plain expression
    before or after its attribute, is accepted in either mode exactly when no early error of
    sec-on-directive-early-errors applies. A slot element and a `title` element of `svelte:head`
    are not such elements (`OnElement`). -/
theorem on_listed (hb : Bare p e) (hslot : Ctx.isSlotElement p.ancestors e = false)
    (hs : e.attributes = l ++ r) (hk : d.kind = .on) (hp : p.Plain syn st src)
    (hx : ∀ i ∈ l ++ .directive d :: r, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js) :
    errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      d.name ≠ "" ∧ (∀ v, d.value = some v → ¬ ContainsText v) ∧
        (RegularLike e → ¬ UnknownModifier d.modifiers ∧ ¬ PassiveConflict d.modifiers) ∧
        (ComponentLike e → d.modifiers = [] ∨ d.modifiers = ["once"]) := by
  have hl : Ctx.frameDuplicates (contentFrame st e.form [.directive d] []) = [] := by
    have h : (DirectiveKind.on == DirectiveKind.let_) = false := rfl
    simp only [contentFrame, plainFrame, fragDecls, letBindings, hk, h, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte, ite_self]
    rfl
  have ht : ∀ e' : Element, Ctx.isTitleElement p.ancestors e' = false := fun e' => by
    cases p <;> simp [Ctx.isTitleElement, Ctx.enclosing, Site.ancestors]
  refine on_accepted syn st o hk (bare_plain syn st hb hs (.inl hk) hx hl) hp ?_
    (by rw [bare_with hs]; exact bare_accepted hb) (bare_events hb hs)
  cases hb with
  | regular h => exact .inl ⟨.inl h, hslot, ht e⟩
  | element h => exact .inl ⟨.inr h, hslot, ht e⟩
  | window h => exact .inr (.inl (.inl h))
  | document h => exact .inr (.inl (.inr (.inl h)))
  | body h => exact .inr (.inl (.inr (.inr h)))
  | component h => exact .inr (.inr (.inl h))
  | svelteComponent h => exact .inr (.inr (.inr (.inl h)))
  | self h => exact .inr (.inr (.inr (.inr h)))

/-- **legacy.let.syntax and legacy.let.early.placement, on each listed element**: a component whose
    template is one of the listed elements other than `svelte:window`, `svelte:document` and
    `svelte:body`, with a `let:` directive that declares distinct names, is accepted in either mode
    (legacy.let.runes-mode) exactly when the directive has a name and its value contains no text. -/
theorem let_listed (hb : Bare p e) (hh : ¬ HostElement e)
    (hs : e.attributes = l ++ r) (hk : d.kind = .let_) (hp : p.Plain syn st src)
    (hx : ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js)
    (hl : Ctx.frameDuplicates (contentFrame st e.form [.directive d] []) = []) :
    errors (check syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      d.name ≠ "" ∧ ∀ v, d.value = some v → ¬ ContainsText v := by
  have ht : ∀ e' : Element, Ctx.isTitleElement p.ancestors e' = false := fun e' => by
    cases p <;> simp [Ctx.isTitleElement, Ctx.enclosing, Site.ancestors]
  have hx' : ∀ i ∈ l ++ .directive d :: r, ∀ f ∈ attrFrags [] [] i, PlainExpr syn st f.js := by
    intro i hi f hf
    rcases List.mem_append.mp hi with h | h
    · exact hx i (hs ▸ List.mem_append_left _ h) f hf
    · rcases List.mem_cons.mp h with rfl | h
      · unfold attrFrags at hf; dsimp only at hf
        rw [ite_eq_left (by rw [hk]; rfl)] at hf; cases hf
      · exact hx i (hs ▸ List.mem_append_right _ h) f hf
  refine let_accepted syn st o hk (bare_plain syn st hb hs (.inr hk) hx' hl) hp ?_
    (by rw [bare_with hs]; exact bare_accepted hb) (bare_events hb hs)
  cases hb with
  | regular h => exact .inl ⟨.inl h, ht e⟩
  | element h => exact .inl ⟨.inr h, ht e⟩
  | window h => exact absurd (.inl h) hh
  | document h => exact absurd (.inr (.inl h)) hh
  | body h => exact absurd (.inr (.inr h)) hh
  | component h => exact .inr (.inl (.inl h))
  | svelteComponent h => exact .inr (.inl (.inr (.inl h)))
  | self h => exact .inr (.inl (.inr (.inr h)))
end
end SvelteStatic.Pkg91AnnexBLegacy01
