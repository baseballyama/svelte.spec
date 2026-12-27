/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the items of the start tags of two source
  texts with the same skeleton are the same up to positions (notation.ws.in-tags,
  notation.ws.optional).
-/
import SvelteSyntax.Pkg00Front03Attr

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- The children of corresponding trees correspond (sec-grammar-notation-goal). -/
theorem H.children (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) :
    All₂ (H C₁.S X₁ C₂.S X₂) t₁.children t₂.children := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · exact kids_rel hN.d₁.2 hN.d₂.2 hN.its
  · exact .nil

/-- The optional value of a directive (sec-directives) is the same up to positions. -/
theorem optValue_rel (E : Inputs C₁ X₁ C₂ X₂) {cs₁ cs₂ : Forest}
    (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c) :
    (optValue C₁ cs₁ h₁).map eValue = (optValue C₂ cs₂ h₂).map eValue := by
  unfold optValue
  rcases pickq_rel [.nt NT.AttributeValue] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.map_some, attrValue_rel E h3 r₁.2.2 (h₁ r₁.1 r₁.2.1) (h₂ r₂.1 r₂.2.1)]

/-- The children of the value node of a directive are complete (sec-grammar-notation-goal). -/
theorem value_ok {v : PNode} (h : Ok v) : ∀ c ∈ v.children, Ok c := by
  intro c hm
  cases v with
  | node => exact child_ok h hm
  | ext => cases hm

/-- The value of a directive with its own value nonterminal (sec-use-directive-syntax,
    sec-class-directive-syntax, sec-style-directive-syntax, sec-transition-directive-syntax). -/
def innerValue (C : Ctx) (value : Nat) (cs : Forest) (hc : ∀ c ∈ cs, Ok c) : Option AttrValue :=
  (pick? [.nt value] cs).bind fun v =>
    optValue C v.1.children (value_ok (hc v.1 v.2.1))

/-- `innerValue` is the same up to positions (sec-directives). -/
theorem innerValue_rel (E : Inputs C₁ X₁ C₂ X₂) (value : Nat) {cs₁ cs₂ : Forest}
    (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c) :
    (innerValue C₁ value cs₁ h₁).map eValue = (innerValue C₂ value cs₂ h₂).map eValue := by
  unfold innerValue
  rcases pickq_rel [.nt value] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.bind_some]
    exact optValue_rel E (h3.children E) _ _

/-- The directive of `bind:`, `on:` and `let:` (sec-bind-directive-syntax, Annex B). -/
def simpleD (C : Ctx) (i : Nat) (cs : Forest) (hc : ∀ c ∈ cs, Ok c) (kind : DirectiveKind)
    (prefixLen : Nat) : Directive :=
  let nameNode := pick? [.nt NT.AttributeName] cs
  let (txt, a) := match nameNode with
    | some c => (C.textOf c.1, c.1.start)
    | none => ("", i + prefixLen)
  let parts := splitBar txt
  let name := parts.headD ""
  let stop := match pick? [.nt NT.AttributeValue] cs, nameNode with
    | some v, _ => v.1.stop
    | none, some c => c.1.stop
    | none, none => i + prefixLen
  { kind, name, modifiers := parts.drop 1, value := optValue C cs hc,
    nameSpan := if nameNode.isSome then ⟨a, a + name.length⟩ else ⟨i, i + prefixLen⟩,
    span := ⟨i, stop⟩ }

/-- `simpleD` is the same up to positions (sec-bind-directive-syntax). -/
theorem simpleD_rel (E : Inputs C₁ X₁ C₂ X₂) {i₁ i₂ : Nat} {cs₁ cs₂ : Forest}
    (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c)
    (kind : DirectiveKind) (l : Nat) :
    eDirective (simpleD C₁ i₁ cs₁ h₁ kind l) = eDirective (simpleD C₂ i₂ cs₂ h₂ kind l) := by
  have hv := optValue_rel E h h₁ h₂
  unfold simpleD
  rcases pickq_rel [.nt NT.AttributeName] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; simp only [eDirective, hv]
  · rw [h1, h2]; simp only [eDirective, hv, (h3.text_of E r₁.2.2).textOf]

/-- The directive of `use:`, `class:` and `style:` (sec-use-directive-syntax,
    sec-class-directive-syntax, sec-style-directive-syntax). -/
def partsD (C : Ctx) (i j : Nat) (cs : Forest) (hc : ∀ c ∈ cs, Ok c) (part value : Nat)
    (kind : DirectiveKind) : Directive :=
  let ps := picks [.nt part] cs
  let first := ps.head?.map (·.1)
  { kind, name := (first.map C.textOf).getD "", modifiers := (ps.drop 1).map (C.textOf ·.1),
    value := innerValue C value cs hc, nameSpan := (first.map (nameSpanOf i)).getD ⟨i, i⟩, span := ⟨i, j⟩ }

/-- `partsD` is the same up to positions (sec-use-directive-syntax). -/
theorem partsD_rel (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest}
    (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c)
    (part value : Nat) (hp : solidNts.contains part = true) (kind : DirectiveKind) :
    eDirective (partsD C₁ i₁ j₁ cs₁ h₁ part value kind) =
      eDirective (partsD C₂ i₂ j₂ cs₂ h₂ part value kind) := by
  have hv := innerValue_rel E value h h₁ h₂
  have hs : [Label.nt part].all solidLabel = true := by simpa [solidLabel] using hp
  have key : (picks [.nt part] cs₁).map (C₁.textOf ·.1) =
      (picks [.nt part] cs₂).map (C₂.textOf ·.1) :=
    (picks_rel _ h).map_eq fun a b h => (h.text_of E a.2.2 hs).textOf
  have name : ∀ (C : Ctx) (cs : Forest),
      (((picks [.nt part] cs).head?.map (·.1)).map C.textOf).getD "" =
        ((picks [.nt part] cs).map (C.textOf ·.1)).head?.getD "" := by
    intro C cs; rw [List.head?_map, Option.map_map]; rfl
  simp only [partsD, eDirective, hv, name, List.map_drop, key]

/-- The directive of `transition:`, `in:`, `out:` and `animate:` (sec-transition-directive-syntax,
    sec-animate-directive-syntax). -/
def namedD (C : Ctx) (i j : Nat) (cs : Forest) (hc : ∀ c ∈ cs, Ok c) (nameNt modNt value : Nat)
    (kind : DirectiveKind) : Directive :=
  let nameNode := pick? [.nt nameNt] cs
  let mods := (picks [.nt modNt] cs).map fun c => C.str (c.1.start + 1) c.1.stop
  { kind, name := (nameNode.map (C.textOf ·.1)).getD "", modifiers := mods,
    value := innerValue C value cs hc, nameSpan := (nameNode.map (nameSpanOf i ·.1)).getD ⟨i, i⟩,
    span := ⟨i, j⟩ }

/-- A text without its first `a` and last `b` code points (sec-grammar-notation-semantics). -/
theorem T.part {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) (a b : Nat) :
    slice C₁.S (t₁.start + a) (t₁.stop - b) = slice C₂.S (t₂.start + a) (t₂.stop - b) := by
  have hl := len_eq h.text h.in₁ h.in₂
  have l1 := h.le₁
  have l2 := h.le₂
  by_cases hb : b ≤ t₁.stop - t₁.start
  · have p1 := slice_part C₁.S (i := t₁.start) (j := t₁.stop) (a := a)
      (b := t₁.stop - t₁.start - b) (by omega)
    have p2 := slice_part C₂.S (i := t₂.start) (j := t₂.stop) (a := a)
      (b := t₂.stop - t₂.start - b) (by omega)
    rw [show t₁.start + (t₁.stop - t₁.start - b) = t₁.stop - b by omega] at p1
    rw [show t₂.start + (t₂.stop - t₂.start - b) = t₂.stop - b by omega] at p2
    rw [p1, p2, h.text, hl]
  · have e1 : slice C₁.S (t₁.start + a) (t₁.stop - b) = [] := by
      apply List.ext_getElem?; intro k; rw [slice_get, ite_eq_right (by omega)]; rfl
    have e2 : slice C₂.S (t₂.start + a) (t₂.stop - b) = [] := by
      apply List.ext_getElem?; intro k; rw [slice_get, ite_eq_right (by omega)]; rfl
    rw [e1, e2]

/-- `namedD` is the same up to positions (sec-transition-directive-syntax). -/
theorem namedD_rel (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest}
    (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (h₁ : ∀ c ∈ cs₁, Ok c) (h₂ : ∀ c ∈ cs₂, Ok c)
    (nameNt modNt value : Nat) (hp : solidNts.contains nameNt = true)
    (hm : solidNts.contains modNt = true) (kind : DirectiveKind) :
    eDirective (namedD C₁ i₁ j₁ cs₁ h₁ nameNt modNt value kind) =
      eDirective (namedD C₂ i₂ j₂ cs₂ h₂ nameNt modNt value kind) := by
  have hv := innerValue_rel E value h h₁ h₂
  have hs : [Label.nt nameNt].all solidLabel = true := by simpa [solidLabel] using hp
  have hs' : [Label.nt modNt].all solidLabel = true := by simpa [solidLabel] using hm
  have key : (picks [.nt modNt] cs₁).map (fun c => C₁.str (c.1.start + 1) c.1.stop) =
      (picks [.nt modNt] cs₂).map (fun c => C₂.str (c.1.start + 1) c.1.stop) :=
    (picks_rel _ h).map_eq fun a b h =>
      congrArg cpsToString ((h.text_of E a.2.2 hs').part 1 0)
  unfold namedD
  rcases pickq_rel [.nt nameNt] h with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · rw [h1, h2]; simp only [eDirective, hv, key]; rfl
  · rw [h1, h2]
    simp only [eDirective, hv, key, Option.map_some, Option.getD_some,
      (h3.text_of E r₁.2.2 hs).textOf]

/-- The kind of a transition directive (sec-transition-directive-syntax) is in the skeleton. -/
theorem kind_rel (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : N C₁.S X₁ C₂.S X₂ NT.TransitionDirective i₁ j₁ c₁ i₂ j₂ c₂) :
    C₁.startsWith i₁ "transition" = C₂.startsWith i₂ "transition" ∧
      C₁.startsWith i₁ "in" = C₂.startsWith i₂ "in" := by
  obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, -⟩, hi⟩ := h
  rw [hb] at hb'; cases hb'
  obtain ⟨a₁, cs₁, r₁, k1, k2, -, k3⟩ := kind_text E.ext₁ hb m1
  obtain ⟨a₂, cs₂, r₂, k4, k5, -, k6⟩ := kind_text E.ext₂ hb m2
  rw [hi, k4] at k1
  cases k1
  rw [k2] at k5
  have get : ∀ {S : Array Nat} {i a : Nat} {l : List Nat}, slice S i a = l →
      ∀ k < l.length, S[i + k]? = l[k]? := by
    intro S i a l h k hk
    have := slice_get S i a k
    rw [h] at this
    split at this
    · exact this.symm
    · rw [List.getElem?_eq_none_iff] at this; omega
  rw [k5] at k3
  have all : ∀ {S : Array Nat} {i a : Nat} (cps : List Nat), slice S i a ∈
      [[116, 114, 97, 110, 115, 105, 116, 105, 111, 110], [105, 110], [111, 117, 116]] →
      (cps = stringToCps "transition" ∨ cps = stringToCps "in") →
      litAt S false cps i = decide (slice S i a = cps) := by
    intro S i a cps h hc
    have c1 : stringToCps "transition" = [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] := by
      decide
    have c2 : stringToCps "in" = [105, 110] := by decide
    rw [c1, c2] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> have g := get h <;>
      have g0 := g 0 (by decide) <;> have g1 := g 1 (by decide) <;>
      simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1
    · rcases hc with rfl | rfl
      · have := litAt_slice (S := S) (a := i)
          (cps := [116, 114, 97, 110, 115, 105, 116, 105, 111, 110])
        have e : litAt S false [116, 114, 97, 110, 115, 105, 116, 105, 111, 110] i = true := by
          have e := items_lit (S := S) (i := i) (j := a) (ts := []) (r := [])
            (cps := [116, 114, 97, 110, 115, 105, 116, 105, 111, 110]) (by simp [items, h])
            (by
              show i ≤ a
              rcases Nat.lt_or_ge a i with hl | hl
              · have := slice_get S i a 0
                rw [h, ite_eq_right (by omega)] at this; cases this
              · exact hl)
          exact e
        rw [e]; decide
      · simp [litAt, g0]
    · rcases hc with rfl | rfl
      · simp [litAt, g0]
      · simp [litAt, g0, g1]
    · rcases hc with rfl | rfl
      · simp [litAt, g0]
      · simp [litAt, g0]
  constructor
  · show litAt C₁.S false _ i₁ = litAt C₂.S false _ i₂
    rw [all _ (k5 ▸ k3) (.inl rfl), all _ k6 (.inl rfl), k5]
  · show litAt C₁.S false _ i₁ = litAt C₂.S false _ i₂
    rw [all _ (k5 ▸ k3) (.inr rfl), all _ k6 (.inr rfl), k5]

/-- **Directives are the same up to positions** (sec-directives). -/
theorem directive_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : directiveAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (directive C₁ t₁ h₁).map eDirective = (directive C₂ t₂ h₂).map eDirective := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [directiveAlts])
  have o₁ := fun c hc => child_ok (c := c) h₁ hc
  have o₂ := fun c hc => child_ok (c := c) h₂ hc
  simp only [directiveAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg some (simpleD_rel E hk o₁ o₂ .bind 5)
  · exact congrArg some (simpleD_rel E hk o₁ o₂ .on 3)
  · exact congrArg some (partsD_rel E hk o₁ o₂ _ _ (by decide) .class_)
  · exact congrArg some (partsD_rel E hk o₁ o₂ _ _ (by decide) .style)
  · exact congrArg some (partsD_rel E hk o₁ o₂ _ _ (by decide) .use)
  · obtain ⟨k1, k2⟩ := kind_rel E hN
    have := namedD_rel E (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂) hk o₁ o₂
      NT.TransitionDirectiveName NT.TransitionDirectiveModifier NT.TransitionDirectiveValue
      (by decide) (by decide) (if C₁.startsWith i₁ "transition" then .transition
        else if C₁.startsWith i₁ "in" then .in_ else .out)
    refine congrArg some (this.trans ?_)
    rw [k1, k2]; rfl
  · exact congrArg some (namedD_rel E hk o₁ o₂ _ _ _ (by decide) (by decide) .animate)
  · exact congrArg some (simpleD_rel E hk o₁ o₂ .let_ 4)

/-! ## Items of start tags -/

/-- An attribute from its name node (sec-attributes-syntax): the part of `attrItem`. -/
def attributeOf (C : Ctx) (a b : Nat) (ics : Forest) (hi : ∀ c ∈ ics, Ok c) (x : PNode) (hx : Ok x) :
    Option AttrItem :=
  match x, hx with
  | .node k xa xb xcs, hx =>
    if hk : k = NT.AttributeShorthand then
      let id := need hx [.nt NT.Identifier] (by subst hk; decide)
      let idn := C.identOf id.1
      let attr : Attribute :=
        { name := idn.name, nameSpan := idn.span,
          value := .expression (C.jsOf .expression id.1) true ⟨xa, xb⟩, span := ⟨a, b⟩ }
      some (.attribute attr)
    else
      let value := match pick? [.nt NT.AttributeValue] ics with
        | some v => attrValue C v.1 (hi v.1 v.2.1)
        | none => .boolean
      let stop := match pick? [.nt NT.AttributeValue] ics with
        | some v => v.1.stop
        | none => xb
      some (.attribute { name := C.str xa xb, nameSpan := ⟨xa, xb⟩, value, span := ⟨a, stop⟩ })
  | .ext _ _ _, _ => none

/-- An alternative of `StartTagItem` (sec-attributes-syntax): the part of `attrItem`. -/
def itemOf (C : Ctx) (t : PNode) (h : Ok t) : Option AttrItem :=
  match t, h with
  | .node m a b ics, hi =>
    if hm : m = NT.AttachTag then
      let e := need hi [.ext .expression] (by subst hm; decide)
      some (.attach (C.jsOf .expression e.1) ⟨a, b⟩)
    else if hm : m = NT.SpreadAttribute then
      let e := need hi [.ext .expression] (by subst hm; decide)
      some (.spread (C.jsOf .expression e.1) ⟨a, b⟩)
    else if hm : m = NT.Directive then
      let d := need hi directiveAlts (by subst hm; decide)
      (directive C d.1 (child_ok hi d.2.1)).map .directive
    else if hm : m = NT.Attribute then
      let x := need hi [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by subst hm; decide)
      attributeOf C a b ics (fun _ hc => child_ok hi hc) x.1 (child_ok hi x.2.1)
    else none
  | .ext _ _ _, _ => none

/-- `attrItem` is `itemOf` of its child (sec-attributes-syntax). -/
theorem attrItem_eq (C : Ctx) {i j : Nat} {cs : Forest} (h : Ok (.node NT.StartTagItem i j cs)) :
    attrItem C (.node NT.StartTagItem i j cs) h =
      itemOf C (need h itemAlts (by decide)).1 (child_ok h (need h itemAlts (by decide)).2.1) := by
  rfl

/-- **An attribute is the same up to positions** (sec-attributes-syntax, attr.syntax.shorthand). -/
theorem attributeOf_rel (E : Inputs C₁ X₁ C₂ X₂) {a₁ b₁ a₂ b₂ : Nat} {cs₁ cs₂ : Forest}
    (hk : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) (o₁ : ∀ c ∈ cs₁, Ok c) (o₂ : ∀ c ∈ cs₂, Ok c)
    {x₁ x₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ x₁ x₂)
    (hl : [Label.nt NT.AttributeShorthand, .nt NT.AttributeName].contains x₁.label = true)
    (h₁ : Ok x₁) (h₂ : Ok x₂) :
    (attributeOf C₁ a₁ b₁ cs₁ o₁ x₁ h₁).map eItem = (attributeOf C₂ a₂ b₂ cs₂ o₂ x₂ h₂).map eItem := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk'⟩ := h.node E hl (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  rcases hn with rfl | rfl
  · simp only [attributeOf, dite_true, Option.map_some, eItem]
    have hx := need_rel h₁ h₂ [.nt NT.Identifier] (by decide) hk'
    have ht := hx.text_of E (need h₁ [.nt NT.Identifier] (by decide)).2.2
    simp only [Ctx.identOf, ht.textOf, eValue, ht.js]
  · have hne : ¬ (NT.AttributeName = NT.AttributeShorthand) := by decide
    have ht := h.text E (by intro n hn; cases hn; decide)
    have hs : C₁.str i₁ j₁ = C₂.str i₂ j₂ := ht.textOf
    simp only [attributeOf, hne, dite_false, Option.map_some, eItem, hs]
    rcases pickq_rel [.nt NT.AttributeValue] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
    · rw [h1, h2]
    · rw [h1, h2]
      simp only [attrValue_rel E h3 r₁.2.2 (o₁ r₁.1 r₁.2.1) (o₂ r₂.1 r₂.2.1)]

/-- **An item of a start tag is the same up to positions** (sec-attributes-syntax); a comment is
    not an item in both. -/
theorem itemOf_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : itemAlts.contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (itemOf C₁ t₁ h₁).map eItem = (itemOf C₂ t₂ h₂).map eItem := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [itemAlts])
  simp only [itemAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have js := fun (hr : [Label.ext .expression] ∈ reqs n) =>
    ((need_rel h₁ h₂ [.ext .expression] hr hk).text_of E (need h₁ [.ext .expression] hr).2.2).js
      .expression
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact congrArg (fun x => some (AttrItem.attach x noSpan)) (js (by decide))
  · exact congrArg (fun x => some (AttrItem.spread x noSpan)) (js (by decide))
  · have hd := need_rel h₁ h₂ directiveAlts (by decide) hk
    have := directive_rel E hd (need h₁ directiveAlts (by decide)).2.2
      (child_ok h₁ (need h₁ directiveAlts (by decide)).2.1)
      (child_ok h₂ (need h₂ directiveAlts (by decide)).2.1)
    have := congrArg (Option.map AttrItem.directive) this
    simp only [Option.map_map] at this
    show Option.map eItem (Option.map AttrItem.directive _) =
      Option.map eItem (Option.map AttrItem.directive _)
    simp only [Option.map_map]
    exact this
  · have hx := need_rel h₁ h₂ [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by decide) hk
    exact attributeOf_rel E hk (fun _ hc => child_ok h₁ hc) (fun _ hc => child_ok h₂ hc) hx
      (need h₁ [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by decide)).2.2 _ _

/-- The options that a partial map gives (sec-grammar-notation-goal). -/
theorem filterMap_rel {α β γ δ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    {e : γ → δ} (hf : ∀ a b, R a b → (f a).map e = (g b).map e) :
    ∀ {l : List α} {l' : List β}, All₂ R l l' → (l.filterMap f).map e = (l'.filterMap g).map e
  | _, _, .nil => rfl
  | _, _, .cons (a := a) (b := b) h hs => by
    have h1 := hf _ _ h
    simp only [List.filterMap_cons]
    cases ha : f a <;> cases hb : g b <;> rw [ha, hb] at h1
    · exact filterMap_rel hf hs
    · cases h1
    · cases h1
    · simp only [Option.map_some, Option.some.injEq] at h1
      simp only [List.map_cons, h1, filterMap_rel hf hs]

/-- **The items of a start tag are the same up to positions** (sec-attributes-syntax). -/
theorem startTag_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (startTag C₁ t₁ h₁).map eItem = (startTag C₂ t₂ h₂).map eItem := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · refine filterMap_rel ?_ (picks_rel [.nt NT.StartTagItem] (kids_rel hN.d₁.2 hN.d₂.2 hN.its))
    rintro ⟨a, ha, hl⟩ ⟨b, hb, hl'⟩ hab
    dsimp only at hab
    obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := hab.node E hl (by simp)
    have hn : n = NT.StartTagItem := by simpa using hn
    subst hn
    dsimp only
    rw [attrItem_eq, attrItem_eq]
    exact itemOf_rel E (need_rel _ _ _ _ hk) (need _ _ _).2.2 _ _
  · rfl

/-- **A static attribute is the same up to positions** (sec-script-element). -/
theorem staticAttr_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (h₁ : Ok t₁) (h₂ : Ok t₂) :
    (staticAttr C₁ t₁ h₁).map eStatic = (staticAttr C₂ t₂ h₂).map eStatic := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
    simp only [staticAttr]
    by_cases hn : n = NT.ComponentStaticAttribute
    · subst hn
      simp only [dite_true, Option.map_some]
      have hx := need_rel h₁ h₂ [.nt NT.ComponentStaticAttributeName] (by decide) hk
      have ht := hx.text_of E (need h₁ [.nt NT.ComponentStaticAttributeName] (by decide)).2.2
      simp only [eStatic, ht.textOf]
      rcases pickq_rel [.nt NT.ComponentStaticAttributeValue] hk with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        have hv := h3.text_of E r₁.2.2
        have hlt : r₁.1.start < r₁.1.stop ∧ r₂.1.start < r₂.1.stop := by
          obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, e₁, e₂, hN, hn, -⟩ := h3.node E r₁.2.2 (by simp)
          have hn : n = NT.ComponentStaticAttributeValue := by simpa using hn
          subst hn
          obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, -⟩, -⟩ := hN
          rw [e₁, e₂]
          exact ⟨value_lt E.ext₁ (.inr rfl) hb m1, value_lt E.ext₂ (.inr rfl) hb' m2⟩
        have hat : C₁.at? r₁.1.start = C₂.at? r₂.1.start := by
          have g1 := slice_get C₁.S r₁.1.start r₁.1.stop 0
          have g2 := slice_get C₂.S r₂.1.start r₂.1.stop 0
          rw [ite_eq_left (by omega), Nat.add_zero] at g1 g2
          show C₁.S[_]? = C₂.S[_]?
          rw [← g1, ← g2, hv.text]
        have hlen := len_eq hv.text hv.in₁ hv.in₂
        have dec : ∀ {a₁ b₁ a₂ b₂ : Nat}, slice C₁.S a₁ b₁ = slice C₂.S a₂ b₂ →
            C₁.decoded true a₁ b₁ = C₂.decoded true a₂ b₂ := by
          intro a₁ b₁ a₂ b₂ h
          show cpsToString (decodeCharRefs C₁.refs true (slice C₁.S a₁ b₁)) =
            cpsToString (decodeCharRefs C₂.refs true (slice C₂.S a₂ b₂))
          rw [E.refs, h]
        have hge : (r₁.1.stop ≥ r₁.1.start + 2) = (r₂.1.stop ≥ r₂.1.start + 2) := by
          rw [eq_iff_iff]; omega
        simp only [Option.map_some, hat, hge, dec (hv.part 1 1), dec hv.text]
    · simp only [hn, dite_false]
  · rfl

/-- **The content of a `textarea` element is the same up to positions** (sec-raw-text-elements). -/
theorem textarea_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : [Label.nt NT.RegularElementTextareaContent].contains t₁.label = true) (h₁ : Ok t₁)
    (h₂ : Ok t₂) :
    eNodes (textareaContent C₁ t₁ h₁) = eNodes (textareaContent C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.RegularElementTextareaContent := by simpa using hn
  subst hn
  have o₁ : ∀ c ∈ hideL c₁, Ok c := fun c hc => child_ok h₁ hc
  have o₂ : ∀ c ∈ hideL c₂, Ok c := fun c hc => child_ok h₂ hc
  obtain ⟨s₁, s₂, he⟩ := exprs_rel E hN (.inr rfl) o₁ o₂
  obtain ⟨⟨⟨l1, z1, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨l2, z2, b', Γ', Δ', hb', m2⟩, -⟩, hi⟩ := hN
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  let f : Chunk → Node := fun
    | .text raw data sp => .text { raw, data, span := sp }
    | .expression e sp => .expressionTag { expr := e, span := sp }
  show eNodes ((chunksIn C₁ (!(exprsOf C₁ (hideL c₁) o₁).isEmpty) i₁ j₁
      (exprsOf C₁ (hideL c₁) o₁)).map f) =
    eNodes ((chunksIn C₂ (!(exprsOf C₂ (hideL c₂) o₂).isEmpty) i₂ j₂
      (exprsOf C₂ (hideL c₂) o₂)).map f)
  generalize exprsOf C₁ (hideL c₁) o₁ = e₁ at s₁ he ⊢
  generalize exprsOf C₂ (hideL c₂) o₂ = e₂ at s₂ he ⊢
  have hem : e₁.isEmpty = e₂.isEmpty := by
    rw [← List.isEmpty_map (f := fun x : Js × Span => eJs x.1), he, List.isEmpty_map]
  have := chunks_rel E (!e₂.isEmpty) hi t1 t2 z1 z2 s₁ s₂ he
  have hf : ∀ c, eNode (f c) = f (eChunk c) := by intro c; cases c <;> simp [f, eNode, eChunk]
  rw [hem, eNodes_map, eNodes_map, List.map_map, List.map_map]
  have hf' : (eNode ∘ f) = (f ∘ eChunk) := funext hf
  rw [hf', ← List.map_map, ← List.map_map, this]

end

end SvelteSyntax.Pkg00Front03
