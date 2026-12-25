/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-01: what an `on:` or `let:` directive adds to
  the diagnostics of the rules of its element.

  `on_adds`: writing an `on:` directive anywhere in the start tag of an element on which
  legacy.on.syntax accepts it adds the early errors of sec-on-directive-early-errors and the
  warning of sec-on-directive-warnings, and changes nothing else. `let_adds`: writing a `let:`
  directive on an element on which legacy.let.early.placement accepts it adds the early errors of
  sec-let-directive-early-errors and snippet.props.let-conflict, and no warning
  (legacy.let.runes-mode).

  Both hold in every context: any component, mode, fragment, enclosing elements, other items of the
  start tag and content.
-/
import SvelteStatic.Pkg91AnnexBLegacy01

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate ComponentLike RegularLike form_beq
  isRegularLike_iff isComponentLike_iff mem_ite)

/-- The element `e` with the items `items` in its start tag. -/
def withItems (e : Element) (items : List AttrItem) : Element := { e with attributes := items }

/-! ## Lists with one more item -/

section
variable {α : Type} {l r : List AttrItem} {d : Directive}

theorem filterMap_skip (f : AttrItem → Option α) (h : f (.directive d) = none) :
    (l ++ .directive d :: r).filterMap f = (l ++ r).filterMap f := by
  simp [h]

theorem findSome_skip (f : AttrItem → Option α) (h : f (.directive d) = none) :
    (l ++ .directive d :: r).findSome? f = (l ++ r).findSome? f := by
  simp [List.findSome?_append, h]

theorem any_skip (f : AttrItem → Bool) (h : f (.directive d) = false) :
    (l ++ .directive d :: r).any f = (l ++ r).any f := by
  simp [h]

theorem filter_skip {g : AttrItem → Option Directive} (hg : g (.directive d) = some d)
    (p : Directive → Bool) (h : p d = false) :
    ((l ++ .directive d :: r).filterMap g).filter p =
      ((l ++ r).filterMap g).filter p := by
  simp [hg, h]

theorem mem_filterMap_insert {g : AttrItem → Option Directive} (hg : g (.directive d) = some d)
    (f : Directive → Option Diagnostic) (D : Diagnostic) :
    D ∈ ((l ++ .directive d :: r).filterMap g).filterMap f ↔
      D ∈ ((l ++ r).filterMap g).filterMap f ∨
        f d = some D := by
  simp only [List.filterMap_append, List.filterMap_cons, hg, List.mem_append]
  cases h : f d with
  | none => simp
  | some E =>
    simp only [List.mem_cons, Option.some.injEq]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h.symm
      · exact .inl (.inr h)
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h.symm)

theorem mem_flatMap_insert {g : AttrItem → Option Directive} (hg : g (.directive d) = some d)
    (f : Directive → List Diagnostic) (D : Diagnostic) :
    D ∈ ((l ++ .directive d :: r).filterMap g).flatMap f ↔
      D ∈ ((l ++ r).filterMap g).flatMap f ∨ D ∈ f d := by
  simp only [List.filterMap_append, List.filterMap_cons, hg, List.flatMap_append, List.flatMap_cons,
    List.mem_append]
  constructor
  · rintro (h | h | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
end

/-- Two lists that differ by the diagnostics `p` and `q`. -/
theorem mem_append_adds {D : Diagnostic} {a a' b b' : List Diagnostic} {p q : Prop}
    (h1 : D ∈ a' ↔ D ∈ a ∨ p) (h2 : D ∈ b' ↔ D ∈ b ∨ q) :
    D ∈ a' ++ b' ↔ D ∈ a ++ b ∨ (p ∨ q) := by
  simp only [List.mem_append, h1, h2]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

theorem adds_nothing {D : Diagnostic} {a a' : List Diagnostic} (h : a' = a) :
    D ∈ a' ↔ D ∈ a ∨ False := by rw [h, or_false]

/-! ## The rules of an element with one more directive -/

/-- What the rules of an element add for one more directive `d` that is an `on:` or a `let:`
    directive, in the terms of the model. -/
inductive Adds (x : Ctx) (ign : List String) (e : Element) (items : List AttrItem) (d : Directive) :
    Diagnostic → Prop where
  | name : d.name = "" → Adds x ign e items d (diag .directive_missing_name d.span)
  | value {v : AttrValue} : d.value = some v → ContainsText v →
      Adds x ign e items d (diag .directive_invalid_value d.span)
  | modifier : d.kind = .on → RegularLike e → UnknownModifier d.modifiers →
      Adds x ign e items d (diag .event_handler_invalid_modifier d.span)
  | passive : d.kind = .on → RegularLike e → PassiveConflict d.modifiers →
      Adds x ign e items d (diag .event_handler_invalid_modifier_combination d.span)
  | component : d.kind = .on → ComponentLike e → d.modifiers ≠ [] → d.modifiers ≠ ["once"] →
      Adds x ign e items d (diag .event_handler_invalid_component_modifier d.span)
  | deprecated : d.kind = .on → x.runes = true → RegularLike e →
      Code.event_directive_deprecated.name ∉ ign →
      Adds x ign e items d (diag .event_directive_deprecated d.span)
  | snippet : d.kind = .let_ → ComponentLike e → Ctx.attrValueOf items "slot" = none →
      (∃ b, Node.snippetBlock b ∈ e.children ∧ b.name.name = "children") →
      Adds x ign e items d (diag .let_directive_snippet_conflict e.span)

theorem mem_directiveDiags_adds (e : Element) (l r : List AttrItem) (d : Directive)
    (D : Diagnostic) :
    D ∈ Ctx.directiveDiags (withItems e (l ++ .directive d :: r)) ↔
      D ∈ Ctx.directiveDiags (withItems e (l ++ r)) ∨
        D ∈ Ctx.directiveDiags (withItems e [.directive d]) := by
  have hf : ∀ a b, RegularLike (withItems e a) ↔ RegularLike (withItems e b) := fun _ _ => Iff.rfl
  simp only [mem_directiveDiags_iff]
  constructor
  · rintro ⟨dr, h, h'⟩
    simp only [withItems, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl ⟨dr, by simp [withItems, h], h'⟩
    · exact .inr ⟨dr, by simp [withItems, h], h'⟩
    · exact .inl ⟨dr, by simp [withItems, h], h'⟩
  · rintro (⟨dr, h, h'⟩ | ⟨dr, h, h'⟩)
    · refine ⟨dr, ?_, h'⟩
      simp only [withItems, List.mem_append, List.mem_cons] at h ⊢
      exact h.elim .inl (fun h => .inr (.inr h))
    · refine ⟨dr, ?_, h'⟩
      simp only [withItems, List.mem_singleton] at h
      simp [withItems, h]

theorem legacy_adds (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (l r : List AttrItem) (d : Directive) (hk : d.kind = .on ∨ d.kind = .let_)
    (hon : d.kind = .on → Ctx.isSlotElement v.ancestors e = false ∧ e.form ≠ .special .fragment)
    (hlet : d.kind = .let_ → ¬ HostElement e) (D : Diagnostic) :
    D ∈ x.legacyElementDiags v ign (withItems e (l ++ .directive d :: r)) ↔
      D ∈ x.legacyElementDiags v ign (withItems e (l ++ r)) ∨
        (d.kind = .let_ ∧ ComponentLike e ∧ Ctx.attrValueOf (l ++ r) "slot" = none ∧
          (∃ b, Node.snippetBlock b ∈ e.children ∧ b.name.name = "children") ∧
          D = diag .let_directive_snippet_conflict e.span) := by
  have ho : (withItems e (l ++ .directive d :: r)).attributes = l ++ .directive d :: r := rfl
  have hn : (withItems e (l ++ r)).attributes = l ++ r := rfl
  have h1 : ∀ i, (withItems e i).form = e.form := fun _ => rfl
  have h2 : ∀ i, (withItems e i).span = e.span := fun _ => rfl
  have h3 : ∀ i, (withItems e i).children = e.children := fun _ => rfl
  have h4 : ∀ i, (withItems e i).name = e.name := fun _ => rfl
  have h5 : ∀ i, Ctx.isSlotElement v.ancestors (withItems e i) = Ctx.isSlotElement v.ancestors e :=
    fun _ => rfl
  have hv : ∀ n, Ctx.attrValueOf (l ++ .directive d :: r) n = Ctx.attrValueOf (l ++ r) n :=
    fun _ => findSome_skip _ rfl
  have ha : attrNames (l ++ .directive d :: r) = attrNames (l ++ r) :=
    by simp [attrNames, List.filterMap_append]
  unfold Ctx.legacyElementDiags
  dsimp only
  simp only [ho, hn, h1, h2, h3, h4, h5, hv, ha]
  have hsum : ∀ q : Prop, q ↔ ((((((False ∨ False) ∨ False) ∨ False) ∨ False) ∨ q) ∨ False) ∨ False := by
    intro q; simp
  rw [hsum (_ ∧ _)]
  refine mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds
    (mem_append_adds (mem_append_adds (adds_nothing ?slotEl) (adds_nothing rfl)) (adds_nothing rfl))
      (adds_nothing ?fragment)) (adds_nothing ?place)) ?snippet) (adds_nothing rfl)) (adds_nothing rfl)
  case slotEl =>
    cases hs : Ctx.isSlotElement v.ancestors e with
    | false => rfl
    | true =>
      have hl : d.kind = .let_ := hk.resolve_left fun h => by
        rw [(hon h).1] at hs; cases hs
      rw [any_skip _ (by simp only [hl]; rfl)]
  case fragment =>
    by_cases hf : e.form = .special .fragment
    · have hl : d.kind = .let_ := hk.resolve_left fun h => (hon h).2 hf
      rw [any_skip _ (by simp only [hl]; rfl)]
    · have : (e.form != .special .fragment) = true := by
        rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, form_beq]; exact hf
      rw [ite_eq_left this, ite_eq_left this]
  case place =>
    by_cases hl : d.kind = .let_
    · have hh : ¬ (e.form == .special .window || e.form == .special .document ||
          e.form == .special .body) = true := fun h => hlet hl ((host_iff e).mp h)
      simp only [hh, Bool.and_false]
    · rw [any_skip _ (by simp only [hk.resolve_right hl]; rfl)]
  case snippet =>
    by_cases hl : d.kind = .let_
    · have hlet' : ∀ f : AttrItem → Bool, f (.directive d) = true →
          (l ++ .directive d :: r).any f = true := fun f hf => by simp [hf]
      have hc : Ctx.isComponentForm e.form = true ↔ ComponentLike e := isComponentLike_iff e
      have hs : ∀ f : Node → Bool, (∀ b, f (.snippetBlock b) = (b.name.name == "children")) →
          (∀ n, f n = true → ∃ b, n = .snippetBlock b) →
          (e.children.any f = true ↔
            ∃ b, Node.snippetBlock b ∈ e.children ∧ b.name.name = "children") := by
        intro f h1 h2
        rw [List.any_eq_true]
        constructor
        · rintro ⟨n, hn, h⟩
          obtain ⟨b, rfl⟩ := h2 n h
          exact ⟨b, hn, by simpa [h1] using h⟩
        · rintro ⟨b, hb, h⟩
          exact ⟨_, hb, by simp [h1, h]⟩
      rw [mem_ite, mem_ite]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
      rw [hs _ (fun _ => rfl) (by intro n hn; split at hn; exact ⟨_, rfl⟩; cases hn), hc]
      constructor
      · rintro ⟨⟨⟨⟨h1, _⟩, h2⟩, h3⟩, h4⟩; exact .inr ⟨hl, h1, h2, h3, h4⟩
      · rintro (⟨⟨⟨⟨h1, _⟩, h2⟩, h3⟩, h4⟩ | ⟨_, h1, h2, h3, h4⟩) <;>
          exact ⟨⟨⟨⟨h1, hlet' _ (by simp only [hl]; rfl)⟩, h2⟩, h3⟩, h4⟩
    · rw [any_skip _ (by simp only [hk.resolve_right hl]; rfl)]
      simp only [hl, false_and, or_false]

/-- `Adds`, as the sum of what each group of rules of `Ctx.elementDiags` adds. -/
theorem adds_iff {x : Ctx} {ign : List String} {e : Element} {items : List AttrItem}
    {d : Directive} (hk : d.kind = .on ∨ d.kind = .let_) {D : Diagnostic} :
    Adds x ign e items d D ↔
      (((((((((((False ∨ False) ∨ False) ∨
        (d.kind = .on ∧ ComponentLike e ∧ d.modifiers ≠ [] ∧ d.modifiers ≠ ["once"] ∧
          D = diag .event_handler_invalid_component_modifier d.span)) ∨ False) ∨ False) ∨ False) ∨
        False) ∨
        (d.kind = .on ∧ x.runes = true ∧ RegularLike e ∧
          Code.event_directive_deprecated.name ∉ ign ∧
          D = diag .event_directive_deprecated d.span)) ∨ False) ∨ False) ∨
        D ∈ Ctx.directiveDiags (withItems e [.directive d])) ∨
        (d.kind = .let_ ∧ ComponentLike e ∧ Ctx.attrValueOf items "slot" = none ∧
          (∃ b, Node.snippetBlock b ∈ e.children ∧ b.name.name = "children") ∧
          D = diag .let_directive_snippet_conflict e.span) := by
  simp only [or_false, false_or, mem_directiveDiags_iff]
  constructor
  · intro h
    cases h with
    | component h1 h2 h3 h4 => exact .inl (.inl (.inl ⟨h1, h2, h3, h4, rfl⟩))
    | deprecated h1 h2 h3 h4 => exact .inl (.inl (.inr ⟨h1, h2, h3, h4, rfl⟩))
    | snippet h1 h2 h3 h4 => exact .inr ⟨h1, h2, h3, h4, rfl⟩
    | name h => exact .inl (.inr ⟨d, List.mem_singleton.mpr rfl, .inl ⟨h, rfl⟩⟩)
    | value h1 h2 =>
      exact .inl (.inr ⟨d, List.mem_singleton.mpr rfl,
        .inr (.inl ⟨(invalid_iff hk).mpr ⟨_, h1, h2⟩, rfl⟩)⟩)
    | modifier h1 h2 h3 =>
      exact .inl (.inr ⟨d, List.mem_singleton.mpr rfl, .inr (.inr ⟨h1, h2, .inl ⟨h3, rfl⟩⟩)⟩)
    | passive h1 h2 h3 =>
      exact .inl (.inr ⟨d, List.mem_singleton.mpr rfl, .inr (.inr ⟨h1, h2, .inr ⟨h3, rfl⟩⟩)⟩)
  · rintro (((⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩) | ⟨d', hd, h⟩) |
      ⟨h1, h2, h3, h4, rfl⟩)
    · exact .component h1 h2 h3 h4
    · exact .deprecated h1 h2 h3 h4
    · cases List.mem_singleton.mp hd
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h1, h2, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
      · exact .name h
      · obtain ⟨v, h1, h2⟩ := (invalid_iff hk).mp h; exact .value h1 h2
      · exact .modifier h1 h2 h3
      · exact .passive h1 h2 h3
    · exact .snippet h1 h2 h3 h4

theorem adds (x : Ctx) (v : FragVisit) (ign : List String) (e : Element) (l r : List AttrItem)
    (d : Directive) (hk : d.kind = .on ∨ d.kind = .let_)
    (hh : e.form ≠ .special .head) (hb : e.form ≠ .special .boundary)
    (ht : Ctx.isTitleElement v.ancestors e = false)
    (hon : d.kind = .on → Ctx.isSlotElement v.ancestors e = false ∧ e.form ≠ .special .fragment)
    (hlet : d.kind = .let_ → ¬ HostElement e) (D : Diagnostic) :
    D ∈ x.elementDiags v ign (withItems e (l ++ .directive d :: r)) ↔
      D ∈ x.elementDiags v ign (withItems e (l ++ r)) ∨ Adds x ign e (l ++ r) d D := by
  have ho : (withItems e (l ++ .directive d :: r)).attributes = l ++ .directive d :: r := rfl
  have hn : (withItems e (l ++ r)).attributes = l ++ r := rfl
  have h1 : ∀ i, (withItems e i).form = e.form := fun _ => rfl
  have h2 : ∀ i, (withItems e i).span = e.span := fun _ => rfl
  have h3 : ∀ i, (withItems e i).children = e.children := fun _ => rfl
  have h4 : ∀ i, (withItems e i).name = e.name := fun _ => rfl
  have h5 : ∀ i, Ctx.isTitleElement v.ancestors (withItems e i) = false := fun _ => ht
  have h6 : ∀ i, Ctx.isComponentLike (withItems e i) = Ctx.isComponentLike e := fun _ => rfl
  have h7 : ∀ i, Ctx.isRegularLike (withItems e i) = Ctx.isRegularLike e := fun _ => rfl
  have h8 : Ctx.thisAttribute? (withItems e (l ++ .directive d :: r)) =
      Ctx.thisAttribute? (withItems e (l ++ r)) := by
    unfold Ctx.thisAttribute?
    rw [ho, hn, filterMap_skip _ rfl]; rfl
  unfold Ctx.elementDiags
  dsimp only
  simp only [ho, hn, h1, h2, h3, h4, h5, h6, h7, h8]
  rw [adds_iff hk]
  refine mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds
    (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds
    (mem_append_adds (mem_append_adds
      (adds_nothing ?special) (adds_nothing ?placement)) (adds_nothing ?title)) ?comp)
      (adds_nothing ?style)) (adds_nothing ?trans)) (adds_nothing ?attrs)) (adds_nothing ?attach))
      ?dep) (adds_nothing ?textarea)) (adds_nothing ?snippets))
      (mem_directiveDiags_adds e l r d D)) (legacy_adds x v ign e l r d hk hon hlet D)
  case special =>
    generalize hq : e.form = form at hh hb hon hlet
    cases form with
    | special k =>
      cases k <;> first
        | exact absurd rfl hh
        | exact absurd rfl hb
        | rfl
        | (dsimp only; rw [any_skip _ rfl])
        | (dsimp only; rw [filterMap_skip _ rfl])
    | _ => rfl
  case placement => rfl
  case title => rfl
  case style =>
    rw [List.filterMap_filterMap, List.filterMap_filterMap]
    refine filterMap_skip _ ?_
    rcases hk with hk | hk <;> simp only [Option.bind_some, hk] <;> rfl
  case attrs => rw [filterMap_skip _ rfl]
  case attach => rw [filterMap_skip _ rfl]
  case textarea => rw [filterMap_skip _ rfl]
  case trans =>
    rw [filter_skip rfl (fun d => d.kind == .transition) (by rcases hk with hk | hk <;> rw [hk] <;> rfl),
      filter_skip rfl (fun d => d.kind == .in_) (by rcases hk with hk | hk <;> rw [hk] <;> rfl),
      filter_skip rfl (fun d => d.kind == .out) (by rcases hk with hk | hk <;> rw [hk] <;> rfl),
      filter_skip rfl (fun d => d.kind == .animate) (by rcases hk with hk | hk <;> rw [hk] <;> rfl)]
  case snippets =>
    have hbind : ∀ g : AttrItem → Option Directive, g (.directive d) = some d → ∀ n : String,
        ((l ++ .directive d :: r).filterMap g).any (fun d => d.kind == .bind && d.name == n) =
          ((l ++ r).filterMap g).any (fun d => d.kind == .bind && d.name == n) := by
      intro g hg n
      rw [List.any_filterMap, List.any_filterMap]
      refine any_skip _ ?_
      rcases hk with hk | hk <;> simp only [hg, hk] <;> rfl
    rw [filterMap_skip (α := Attribute) _ rfl]
    simp (discharger := rfl) only [hbind]
  case comp =>
    by_cases hc : ComponentLike e
    · rw [ite_eq_left ((isComponentLike_iff e).mpr hc), ite_eq_left ((isComponentLike_iff e).mpr hc),
        mem_filterMap_insert rfl]
      refine or_congr Iff.rfl ?_
      rcases hk with hk | hk
      · simp only [hk]
        by_cases hm : (d.modifiers.isEmpty || d.modifiers == ["once"]) = true
        · rw [ite_eq_left hm]
          simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hm
          simp only [reduceCtorEq, false_iff]
          rintro ⟨_, _, h1, h2, _⟩
          exact hm.elim h1 h2
        · rw [ite_eq_right hm]
          simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, not_or] at hm
          simp only [Option.some.injEq]
          exact ⟨fun h => ⟨trivial, hc, hm.1, hm.2, h.symm⟩, fun h => h.2.2.2.2.symm⟩
      · simp [hk]
    · have hc' : ¬ Ctx.isComponentLike e = true := fun h => hc ((isComponentLike_iff e).mp h)
      rw [ite_eq_right hc', ite_eq_right hc']
      simp [hc]
  case dep =>
    by_cases hc : x.runes = true ∧ RegularLike e
    · have hc' : (x.runes && Ctx.isRegularLike e) = true := by
        rw [Bool.and_eq_true, isRegularLike_iff]; exact hc
      rw [ite_eq_left hc', ite_eq_left hc', mem_flatMap_insert rfl]
      refine or_congr Iff.rfl ?_
      rcases hk with hk | hk
      · simp only [hk]
        rw [ite_eq_left (by rfl), mem_warn]
        exact ⟨fun h => ⟨trivial, hc.1, hc.2, h.1, h.2⟩, fun h => h.2.2.2⟩
      · simp only [hk]
        rw [ite_eq_right (by decide)]
        simp
    · have hc' : ¬ (x.runes && Ctx.isRegularLike e) = true := by
        rw [Bool.and_eq_true, isRegularLike_iff]; exact hc
      rw [ite_eq_right hc', ite_eq_right hc']
      simp only [List.not_mem_nil, false_or, false_iff]
      exact fun h => hc ⟨h.2.1, h.2.2.1⟩
/-! ## The statements for `on:` and `let:` -/

/-- The elements on which legacy.on.syntax accepts an `on:` directive: a regular element, a
    `svelte:element`, `svelte:window`, `svelte:document`, `svelte:body`, a component,
    `svelte:component` or `svelte:self`. A slot element and the `title` element of `svelte:head` are
    elements of their own (sec-classifyelement, sec-svelte-head-title), which have the rules
    legacy.slot.early.attribute and `title_illegal_attribute`. -/
def OnElement (anc : List Anc) (e : Element) : Prop :=
  (RegularLike e ∧ Ctx.isSlotElement anc e = false ∧ Ctx.isTitleElement anc e = false) ∨
    HostElement e ∨ ComponentLike e

/-- The elements on which legacy.let.early.placement accepts a `let:` directive: a component, a
    regular element, a slot element, a `svelte:element`, `svelte:component`, `svelte:self` or
    `svelte:fragment`, except the `title` element of `svelte:head`, which has no attributes. -/
def LetElement (anc : List Anc) (e : Element) : Prop :=
  (RegularLike e ∧ Ctx.isTitleElement anc e = false) ∨ ComponentLike e ∨
    e.form = .special .fragment

/-- The early errors of an `on:` directive `d` on the element `e`
    (sec-on-directive-early-errors): legacy.on.early.missing-name, legacy.on.early.value,
    legacy.on.early.modifier, legacy.on.early.passive and legacy.on.early.component-modifier. -/
inductive OnError (e : Element) (d : Directive) : Diagnostic → Prop where
  | name : d.name = "" → OnError e d (diag .directive_missing_name d.span)
  | value {v : AttrValue} : d.value = some v → ContainsText v →
      OnError e d (diag .directive_invalid_value d.span)
  | modifier : RegularLike e → UnknownModifier d.modifiers →
      OnError e d (diag .event_handler_invalid_modifier d.span)
  | passive : RegularLike e → PassiveConflict d.modifiers →
      OnError e d (diag .event_handler_invalid_modifier_combination d.span)
  | component : ComponentLike e → d.modifiers ≠ [] → d.modifiers ≠ ["once"] →
      OnError e d (diag .event_handler_invalid_component_modifier d.span)

/-- The errors of a `let:` directive `d` on an element that accepts it
    (sec-let-directive-early-errors): legacy.let.early.missing-name, legacy.let.early.value, and
    snippet.props.let-conflict, to which the clause refers. -/
inductive LetError (e : Element) (items : List AttrItem) (d : Directive) : Diagnostic → Prop where
  | name : d.name = "" → LetError e items d (diag .directive_missing_name d.span)
  | value {v : AttrValue} : d.value = some v → ContainsText v →
      LetError e items d (diag .directive_invalid_value d.span)
  | snippet : ComponentLike e → Ctx.attrValueOf items "slot" = none →
      (∃ b, Node.snippetBlock b ∈ e.children ∧ b.name.name = "children") →
      LetError e items d (diag .let_directive_snippet_conflict e.span)

theorem form_title {anc : List Anc} {e : Element} (h : e.form ≠ .regular) :
    Ctx.isTitleElement anc e = false := by
  have : (e.form == .regular) = false := by rw [← Bool.not_eq_true, form_beq]; exact h
  simp [Ctx.isTitleElement, this]

theorem form_slot {anc : List Anc} {e : Element} (h : e.form ≠ .regular) :
    Ctx.isSlotElement anc e = false := by
  have : (e.form == .regular) = false := by rw [← Bool.not_eq_true, form_beq]; exact h
  simp [Ctx.isSlotElement, this]

/-- **legacy.on.syntax, "subject to the early errors below"**: writing an `on:` directive `d` at any
    place in the start tag of an element that accepts it changes the diagnostics of the rules of
    the element by its early errors (`OnError`) and the warning `event_directive_deprecated`
    (legacy.on.deprecated), and by nothing else; for every component, mode and context. -/
theorem on_adds (x : Ctx) (v : FragVisit) (ign : List String) (e : Element) (l r : List AttrItem)
    (d : Directive) (hk : d.kind = .on) (hf : OnElement v.ancestors e) (D : Diagnostic) :
    D ∈ x.elementDiags v ign (withItems e (l ++ .directive d :: r)) ↔
      D ∈ x.elementDiags v ign (withItems e (l ++ r)) ∨ OnError e d D ∨
        (x.runes = true ∧ RegularLike e ∧ Code.event_directive_deprecated.name ∉ ign ∧
          D = diag .event_directive_deprecated d.span) := by
  have hforms : e.form ≠ .special .head ∧ e.form ≠ .special .boundary ∧
      e.form ≠ .special .fragment ∧ Ctx.isSlotElement v.ancestors e = false ∧
      Ctx.isTitleElement v.ancestors e = false := by
    rcases hf with ⟨h | h, h1, h2⟩ | (h | h | h) | (h | h | h)
    · simp [h, h1, h2]
    · simp [h, h1, h2]
    all_goals
      have hr : e.form ≠ .regular := by simp [h]
      simp [h, form_title hr, form_slot hr]
  have hl : ¬ d.kind = .let_ := by simp [hk]
  rw [adds x v ign e l r d (.inl hk) hforms.1 hforms.2.1 hforms.2.2.2.2
    (fun _ => ⟨hforms.2.2.2.1, hforms.2.2.1⟩) (fun h => absurd h hl)]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | name h => exact .inl (.name h)
    | value h1 h2 => exact .inl (.value h1 h2)
    | modifier _ h1 h2 => exact .inl (.modifier h1 h2)
    | passive _ h1 h2 => exact .inl (.passive h1 h2)
    | component _ h1 h2 h3 => exact .inl (.component h1 h2 h3)
    | deprecated _ h1 h2 h3 => exact .inr ⟨h1, h2, h3, rfl⟩
    | snippet h => exact absurd h hl
  · rcases h with h | ⟨h1, h2, h3, rfl⟩
    · cases h with
      | name h => exact .name h
      | value h1 h2 => exact .value h1 h2
      | modifier h1 h2 => exact .modifier hk h1 h2
      | passive h1 h2 => exact .passive hk h1 h2
      | component h1 h2 h3 => exact .component hk h1 h2 h3
    · exact .deprecated hk h1 h2 h3

/-- **legacy.let.syntax, "subject to the early errors below"**, and **legacy.let.runes-mode,
    "without a warning"**: writing a `let:` directive `d` at any place in the start tag of an
    element that accepts it changes the diagnostics of the rules of the element by its errors
    (`LetError`) and by nothing else, so by no warning; for every component, mode and context. -/
theorem let_adds (x : Ctx) (v : FragVisit) (ign : List String) (e : Element) (l r : List AttrItem)
    (d : Directive) (hk : d.kind = .let_) (hf : LetElement v.ancestors e) (D : Diagnostic) :
    D ∈ x.elementDiags v ign (withItems e (l ++ .directive d :: r)) ↔
      D ∈ x.elementDiags v ign (withItems e (l ++ r)) ∨ LetError e (l ++ r) d D := by
  have hforms : e.form ≠ .special .head ∧ e.form ≠ .special .boundary ∧ ¬ HostElement e ∧
      Ctx.isTitleElement v.ancestors e = false := by
    rcases hf with ⟨h | h, h1⟩ | (h | h | h) | h
    · simp [h, h1, HostElement]
    · simp [h, h1, HostElement]
    all_goals
      have hr : e.form ≠ .regular := by simp [h]
      simp [h, form_title hr, HostElement]
  have hl : ¬ d.kind = .on := by simp [hk]
  rw [adds x v ign e l r d (.inr hk) hforms.1 hforms.2.1 hforms.2.2.2 (fun h => absurd h hl)
    (fun _ => hforms.2.2.1)]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | name h => exact .name h
    | value h1 h2 => exact .value h1 h2
    | snippet _ h1 h2 h3 => exact .snippet h1 h2 h3
    | modifier h | passive h | component h | deprecated h => exact absurd h hl
  · cases h with
    | name h => exact .name h
    | value h1 h2 => exact .value h1 h2
    | snippet h1 h2 h3 => exact .snippet hk h1 h2 h3

/-- The errors of a `let:` directive are errors: none is a warning (legacy.let.runes-mode). -/
theorem LetError.severity {e : Element} {items : List AttrItem} {d : Directive} {D : Diagnostic}
    (h : LetError e items d D) : D.severity = .error := by cases h <;> rfl

/-- The early errors of an `on:` directive are errors. -/
theorem OnError.severity {e : Element} {d : Directive} {D : Diagnostic} (h : OnError e d D) :
    D.severity = .error := by cases h <;> rfl

end SvelteStatic.Pkg91AnnexBLegacy01
