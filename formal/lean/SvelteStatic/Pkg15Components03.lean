/-
  Annex D.3 (SvelteStatic), package 15-components-03: the component name expression of a component
  element (sec-componentnameexpression) and IsDynamicComponentElement
  (sec-isdynamiccomponentelement).

  * `rootName`, `pathOf`: the root identifier of a component name and the property names after it.
    `splitDots_join`: they are the parts of the name, for every number of parts.
  * component.name.capitalized, component.name.dotted, the static half: `component_reference` and
    `component_innermost`, on the structure of the template (`ElementScope`).
  * component.dynamic.static, component.dynamic.legacy, the static half: `isDynamic_iff`,
    `dynamic_legacy`, `let_static`, and `component_non_reactive` for the warning
    `non_reactive_update` of `check`.

  The runtime half, which uses `isDynamic` and the same scopes, is in
  SvelteRender/Pkg15Components03*.lean; component.name.unresolved, "This is not a compile error",
  is in Pkg15Components03Unresolved.lean.
-/
import SvelteStatic.Pkg14ElementDirectives01Scope
import SvelteStatic.Pkg14ElementDirectives01Counts

namespace SvelteStatic.Pkg15Components03

open SvelteCore SvelteStatic.Pkg14ElementDirectives01

/-! ## The component name expression (sec-componentnameexpression) -/

/-- The parts of a component name: the part before the first `.` and the parts after each `.`
    (sec-componentnameexpression). -/
def splitDots : List Char → List Char × List (List Char)
  | [] => ([], [])
  | '.' :: cs => let r := splitDots cs; ([], r.1 :: r.2)
  | c :: cs => let r := splitDots cs; (c :: r.1, r.2)

/-- The root identifier of a component name: "the part before the first `.`, or the whole name"
    (sec-componentnameexpression). -/
def rootName (name : String) : String := String.ofList (splitDots name.toList).1

/-- The property names of the component name expression, in order: `b` and `c` for `a.b.c`, which is
    `(a.b).c` (sec-componentnameexpression). -/
def pathOf (name : String) : List String := (splitDots name.toList).2.map String.ofList

/-- The component name with the root `r` and the property names `ps` (sec-component-reference). -/
def joinName (r : String) (ps : List String) : String :=
  String.ofList (r.toList ++ ps.flatMap (fun p => '.' :: p.toList))

theorem splitDots_cons {c : Char} (h : c ≠ '.') (cs : List Char) :
    splitDots (c :: cs) = (c :: (splitDots cs).1, (splitDots cs).2) := by
  rw [splitDots]
  intro h'; exact h h'

theorem splitDots_plain : ∀ (cs : List Char), '.' ∉ cs → ∀ rest,
    splitDots (cs ++ rest) = (cs ++ (splitDots rest).1, (splitDots rest).2)
  | [], _, rest => rfl
  | c :: cs, h, rest => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, splitDots_cons (fun e => h.1 e.symm), splitDots_plain cs h.2 rest]
    rfl

theorem splitDots_join : ∀ (r : List Char) (ps : List (List Char)), '.' ∉ r → (∀ p ∈ ps, '.' ∉ p) →
    splitDots (r ++ ps.flatMap (fun p => '.' :: p)) = (r, ps)
  | r, [], h, _ => by
    rw [splitDots_plain r h]; simp [splitDots]
  | r, p :: ps, h, hp => by
    rw [splitDots_plain r h, List.flatMap_cons, List.cons_append, splitDots,
      splitDots_join p ps (hp p List.mem_cons_self) (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    simp

/-- **The parts of a name with any number of dots**: the root of `r.p₁.….pₙ` is `r`, and its
    property names are `p₁, …, pₙ` (sec-componentnameexpression, component.name.dotted). -/
theorem name_parts (r : String) (ps : List String) (hr : '.' ∉ r.toList)
    (hp : ∀ p ∈ ps, '.' ∉ p.toList) :
    rootName (joinName r ps) = r ∧ pathOf (joinName r ps) = ps := by
  have h := splitDots_join r.toList (ps.map String.toList) hr
    (by intro q hq; obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hq; exact hp p hm)
  rw [List.flatMap_map] at h
  unfold rootName pathOf joinName
  rw [String.toList_ofList, h]
  exact ⟨String.ofList_toList, by simp [List.map_map, Function.comp_def]⟩

/-- Every name is such a join, of parts without dots (sec-componentnameexpression). -/
theorem splitDots_spec : ∀ cs : List Char, '.' ∉ (splitDots cs).1 ∧
    (∀ p ∈ (splitDots cs).2, '.' ∉ p) ∧
    cs = (splitDots cs).1 ++ (splitDots cs).2.flatMap (fun p => '.' :: p)
  | [] => by simp [splitDots]
  | c :: cs => by
    obtain ⟨h1, h2, h3⟩ := splitDots_spec cs
    by_cases hc : c = '.'
    · subst hc
      rw [splitDots]
      refine ⟨by simp, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h1
        · exact h2 p hp
      · rw [List.flatMap_cons, List.nil_append, List.cons_append, ← h3]
    · rw [splitDots_cons hc]
      refine ⟨?_, h2, by rw [List.cons_append, ← h3]⟩
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hc h.symm
      · exact h1 h

/-- Whether the component name contains `.` (step 5 of IsDynamicComponentElement)
    (sec-isdynamiccomponentelement). -/
def isDotted (name : String) : Bool := name.toList.contains '.'

/-- A name without `.` is its own root and has no property names (component.name.capitalized). -/
theorem name_plain {name : String} (h : isDotted name = false) :
    rootName name = name ∧ pathOf name = [] := by
  have h' : '.' ∉ name.toList := by simpa [isDotted] using h
  have := splitDots_join name.toList [] h' (by simp)
  simp only [List.flatMap_nil, List.append_nil] at this
  unfold rootName pathOf
  rw [this]
  exact ⟨String.ofList_toList, rfl⟩

/-- A name with `.` has at least one property name (component.name.dotted). -/
theorem name_dotted {name : String} : isDotted name = true ↔ pathOf name ≠ [] := by
  constructor
  · intro h hp
    obtain ⟨h1, _, h3⟩ := splitDots_spec name.toList
    have hp' : (splitDots name.toList).2 = [] := List.map_eq_nil_iff.mp hp
    rw [hp', List.flatMap_nil, List.append_nil] at h3
    rw [← h3] at h1
    exact h1 (by simpa [isDotted] using h)
  · intro h
    cases hd : isDotted name with
    | true => rfl
    | false => exact absurd (name_plain hd).2 h

/-- The root is the name that the static semantics uses for the reference of a component name
    (`firstSegment`, sec-identifier-resolution). No component name contains `?`
    (sec-component-elements-syntax), which `firstSegment` splits for the names of directives. -/
theorem rootName_first {name : String} (h : '?' ∉ name.toList) :
    firstSegment name = rootName name := by
  unfold firstSegment rootName
  congr 1
  generalize name.toList = cs at h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    by_cases hc : c = '.'
    · subst hc; rfl
    · rw [splitDots_cons hc]
      unfold segmentChars
      split
      · rename_i e; cases e
      · rename_i e; cases e; exact absurd rfl hc
      · rename_i e; cases e; exact absurd rfl h.1
      · rename_i e; cases e; simp only [ih h.2]

/-! ## The binding of a component element (component.name.capitalized, component.name.dotted) -/

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- The component name of a component element is a reference of the component, made in the template
    outside every function, in the scope `env` of the element, and it denotes
    ResolveBinding(root, `env`) (sec-resolvebinding). -/
theorem component_occ {e : Element} {env : Env} (he : ElementScope st c e env)
    (hf : e.form = .component) (hq : '?' ∉ e.name.toList) :
    ∃ r ∈ refOccs syn st c, r.ref = ⟨rootName e.name, e.nameSpan, .read, 0, false⟩ ∧
      r.occ.place = .template ∧ r.occ.role = .expression ∧ r.occ.env = env ∧
      r.binding = resolve env (rootName e.name) := by
  obtain ⟨v, hv, hn, rfl⟩ := (elementScope_iff st c e env).mpr he
  rw [← rootName_first hq]
  refine ⟨⟨⟨firstSegment e.name, e.nameSpan, .read, 0, false⟩,
    ⟨⟨.expression, e.nameSpan, firstSegment e.name⟩, v.env, .template, .expression, v.ancestors⟩⟩,
    ?_, rfl, rfl, rfl, rfl, rfl⟩
  have h : (⟨⟨firstSegment e.name, e.nameSpan, .read, 0, false⟩,
      ⟨⟨.expression, e.nameSpan, firstSegment e.name⟩, v.env, .template, .expression,
        v.ancestors⟩⟩ : RefOcc) ∈ (fragVisits st c).flatMap nameRefs := by
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, hn, ?_⟩⟩
    dsimp only
    refine List.mem_append_left _ ?_
    rw [hf]
    exact List.mem_singleton.mpr rfl
  simp [refOccs, h]

/-- **component.name.capitalized, component.name.dotted, the binding** (sec-component-reference:
    "The root identifier is resolved in the scope of the component element"): for a component
    element anywhere in the template, whatever its name (non-ASCII letters, `$`, a lowercase root),
    the reference that its name makes denotes the binding `b` exactly when `b` is the binding of the
    innermost scope around the element that declares the root. -/
theorem component_innermost {e : Element} {env : Env} (he : ElementScope st c e env)
    (hf : e.form = .component) (hq : '?' ∉ e.name.toList) (b : Binding) :
    (∃ r ∈ refOccs syn st c, r.ref = ⟨rootName e.name, e.nameSpan, .read, 0, false⟩ ∧
      r.occ.env = env ∧ r.binding = some b) ↔
      ∃ pre fr post, env = pre ++ fr :: post ∧ (∀ f ∈ pre, f.lookup (rootName e.name) = none) ∧
        fr.lookup (rootName e.name) = some b := by
  rw [← resolve_innermost]
  constructor
  · rintro ⟨r, _, hr, henv, hb⟩
    rw [← hb, RefOcc.binding, hr, henv]
  · intro h
    obtain ⟨r, hr, h1, -, -, h2, h3⟩ := component_occ syn st c he hf hq
    exact ⟨r, hr, h1, h2, h3.trans h⟩

/-! ## IsDynamicComponentElement (sec-isdynamiccomponentelement) -/

/-- The runes that make a variable reactive: `$state`, `$state.raw`, `$derived`, `$derived.by` and
    `$props` (sec-isdynamiccomponentelement). -/
def reactiveRune : Rune → Bool
  | .state | .stateRaw | .derived | .derivedBy | .props => true
  | _ => false

/-- Whether a binding is reactive (sec-isdynamiccomponentelement): not an import, a function, a
    class or a snippet, and not a variable of a script or of a declaration tag without one of the
    runes of `reactiveRune`. `dr sp` is a fact about JavaScript, the parameter of the model for
    declaration tags (whose declarators the abstract syntax does not keep): whether the name
    declared at `sp` belongs to a declarator of a declaration tag with such a rune
    (decl.state, decl.derived). -/
def reactiveBinding (dr : Span → Bool) (b : Binding) : Bool :=
  match b.form with
  | .import_ | .typeImport | .function_ | .class_ | .snippet => false
  | .var_ | .let_ | .const_ => (bindingRune syn c b).any reactiveRune
  | .declLet | .declConst => dr b.span
  | .eachItem | .eachIndex | .snippetParam | .constTag | .thenValue | .catchError
  | .letDirective => true

/-- The ordinary bindings, one constructor for each kind that sec-isdynamiccomponentelement lists:
    an import, a function or class declaration, a variable of a script without a rune that creates
    reactive state or reads props, and (spec text corrected by this package) the name of a snippet
    block and a variable of a declaration tag without such a rune (decl.evaluate-once: "The
    resulting binding is not reactive"). -/
inductive Ordinary (dr : Span → Bool) (b : Binding) : Prop where
  | «import» : b.form = .import_ ∨ b.form = .typeImport → Ordinary dr b
  | function : b.form = .function_ → Ordinary dr b
  | «class» : b.form = .class_ → Ordinary dr b
  | «variable» : b.form = .var_ ∨ b.form = .let_ ∨ b.form = .const_ →
      (∀ r, bindingRune syn c b = some r → r ≠ .state ∧ r ≠ .stateRaw ∧ r ≠ .derived ∧
        r ≠ .derivedBy ∧ r ≠ .props) → Ordinary dr b
  | snippet : b.form = .snippet → Ordinary dr b
  | declaration : b.form = .declLet ∨ b.form = .declConst → dr b.span = false → Ordinary dr b

theorem reactiveRune_false (r : Rune) : reactiveRune r = false ↔
    r ≠ .state ∧ r ≠ .stateRaw ∧ r ≠ .derived ∧ r ≠ .derivedBy ∧ r ≠ .props := by
  cases r <;> simp [reactiveRune]

/-- "Every other binding is reactive" (sec-isdynamiccomponentelement). -/
theorem reactive_iff (dr : Span → Bool) (b : Binding) :
    reactiveBinding syn c dr b = false ↔ Ordinary syn c dr b := by
  have hr : (bindingRune syn c b).any reactiveRune = false ↔ ∀ r, bindingRune syn c b = some r →
      r ≠ .state ∧ r ≠ .stateRaw ∧ r ≠ .derived ∧ r ≠ .derivedBy ∧ r ≠ .props := by
    cases bindingRune syn c b with
    | none => simp
    | some r => simp only [Option.any_some, reactiveRune_false, Option.some.injEq, forall_eq']
  unfold reactiveBinding
  constructor
  · intro h
    cases hf : b.form <;> rw [hf] at h <;> dsimp only at h
    case var_ => exact .variable (.inl hf) (hr.mp h)
    case let_ => exact .variable (.inr (.inl hf)) (hr.mp h)
    case const_ => exact .variable (.inr (.inr hf)) (hr.mp h)
    case function_ => exact .function hf
    case class_ => exact .class hf
    case import_ => exact .import (.inl hf)
    case typeImport => exact .import (.inr hf)
    case snippet => exact .snippet hf
    case declLet => exact .declaration (.inl hf) h
    case declConst => exact .declaration (.inr hf) h
    all_goals cases h
  · intro h
    cases h with
    | «import» h => rcases h with h | h <;> rw [h]
    | function h => rw [h]
    | «class» h => rw [h]
    | «variable» h h' => rcases h with h | h | h <;> rw [h] <;> exact hr.mpr h'
    | snippet h => rw [h]
    | declaration h h' => rcases h with h | h <;> rw [h] <;> exact h'

/-- IsDynamicComponentElement for an element with the component name `name` in the scope `env`, in a
    component whose mode is `m`, step by step (sec-isdynamiccomponentelement). -/
def isDynamicIn (m : Mode) (dr : Span → Bool) (env : Env) (name : String) : Bool :=
  if m != .runes then false
  else match resolve env (rootName name) with
    | none => false
    | some b => isDotted name || reactiveBinding syn c dr b

/-- IsDynamicComponentElement (sec-isdynamiccomponentelement), with the mode of the component
    (sec-determinecomponentmode). -/
def isDynamic (dr : Span → Bool) (env : Env) (name : String) : Bool :=
  isDynamicIn syn c (determineMode syn st o c) dr env name

/-- What the algorithm decides (sec-isdynamiccomponentelement): the element is dynamic exactly when
    the component is in runes mode, the root denotes a binding, and the name contains `.` or that
    binding is not ordinary. -/
theorem isDynamic_iff (dr : Span → Bool) (env : Env) (name : String) :
    isDynamic syn st o c dr env name = true ↔
      determineMode syn st o c = .runes ∧ ∃ b, resolve env (rootName name) = some b ∧
        ('.' ∈ name.toList ∨ ¬ Ordinary syn c dr b) := by
  unfold isDynamic isDynamicIn
  cases determineMode syn st o c with
  | legacy => simp
  | runes =>
    cases resolve env (rootName name) with
    | none => simp
    | some b => simp [← reactive_iff, isDotted]

/-- **component.dynamic.legacy, the classification**: in legacy mode no component element is
    dynamic, whatever its name, its scope and the binding of its root, a reassigned top-level
    variable included. (`SvelteRender.Pkg15Components03.legacy_never_switches` states what
    follows at run time.) -/
theorem dynamic_legacy (h : determineMode syn st o c = .legacy) (dr : Span → Bool) (env : Env)
    (name : String) : isDynamic syn st o c dr env name = false := by
  rw [← Bool.not_eq_true, isDynamic_iff, h]
  rintro ⟨h, _⟩; cases h

/-- **component.dynamic.static, the classification**: in runes mode too, an element whose name
    has no `.` and denotes a plain `let` or `var` variable of a script is static, whether or not
    the variable is reassigned. -/
theorem let_static (dr : Span → Bool) {env : Env} {name : String} (hd : '.' ∉ name.toList)
    {b : Binding} (hb : resolve env name = some b) (hf : b.form = .let_ ∨ b.form = .var_)
    (hn : bindingRune syn c b = none) : isDynamic syn st o c dr env name = false := by
  have hr := (name_plain (name := name) (by simpa [isDotted] using hd)).1
  rw [← Bool.not_eq_true, isDynamic_iff, hr]
  rintro ⟨-, b', hb', h⟩
  rw [hb] at hb'
  cases hb'
  rcases h with h | h
  · exact hd h
  · refine h (.variable ?_ (by rw [hn]; intro r h; cases h))
    rcases hf with hf | hf
    · exact .inr (.inl hf)
    · exact .inl hf

/-- **component.dynamic.static, the warning**: in runes mode, `check` reports
    `non_reactive_update` for a plain `let` or `var` variable of a script that is reassigned and
    that the name of a component element denotes, unless a `svelte-ignore` comment suppresses the
    warning (sec-state-warnings, state.warn.non-reactive-update). By `let_static`, the element is
    then static when its name has no `.`. -/
theorem component_non_reactive (hr : (mkCtx syn st o c).runes = true) {e : Element} {env : Env}
    (he : ElementScope st c e env) (hc : e.form = .component) (hq : '?' ∉ e.name.toList)
    {b : Binding} (hb : resolve env (rootName e.name) = some b)
    (hf : b.form = .let_ ∨ b.form = .var_) (hn : bindingRune syn c b = none)
    (hs : b ∈ (instanceFrame st c).bindings ∨
      b ∈ (mkCtx syn st o c).modItems.flatMap (itemBindings .module))
    (ha : (mkCtx syn st o c).reassigned b = true)
    (hi : (mkCtx syn st o c).suppressed (diag .non_reactive_update b.span) = false) :
    diag .non_reactive_update b.span ∈ check syn st o c := by
  have h : diag .non_reactive_update b.span ∈ (mkCtx syn st o c).checkNonReactive := by
    obtain ⟨r, hr', href, hp, hro, -, hbi⟩ := component_occ syn st c he hc hq
    unfold Ctx.checkNonReactive
    rw [ite_eq_right (by simp [hr])]
    dsimp only
    refine List.mem_filterMap.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append.mpr hs, ?_⟩, ?_⟩
    · have : (b.form == .let_ || b.form == .var_) = true := by rcases hf with h | h <;> rw [h] <;> rfl
      rw [this]; simp only [mkCtx, hn]; rfl
    · rw [ite_eq_left]
      rw [Bool.and_eq_true]
      refine ⟨by rw [ha]; rfl, List.any_eq_true.mpr ⟨r, hr', ?_⟩⟩
      rw [hp, href, hro, hbi, hb]
      simp [sameBinding_self]
  unfold check
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, by rw [hi]; rfl⟩
  simp [Ctx.base, h]

end SvelteStatic.Pkg15Components03
