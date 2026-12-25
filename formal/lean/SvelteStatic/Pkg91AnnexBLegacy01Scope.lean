/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-01: the scope of the bindings of `let:`
  directives (sec-let-directive-scoping) and legacy.let.constant.

  `check` declares the names of the `let:` directives of an element in the scope of its whole
  content and nowhere else. That is not the scope of the specification in two places:

  * the start tag of an element, a `svelte:fragment` or a component with a `slot` attribute is in
    the scope of its own `let:` directives (`<p slot="s" let:x title={x}>`);
  * on a component without a `slot` attribute the names are declared for the default slot content
    only, so an element for a named slot among its children does not see them. An element with
    `slot="default"` is in the default slot content and sees them (the reference does not support
    this, sec-annex-f-let-default-slot).

  `nodeEnv` is the scope chain of the tags of a node with both corrections. `checkLets` is `check`
  with the diagnostics that depend on what an assigned name denotes (`ScopeCode`: the rules of
  assignments and of `bind:` expressions, `Ctx.checkAssignments` and `Ctx.checkBinds`) computed in
  these scopes. The subcommand `check-lets` runs it; the generated tests of the package compare it
  with the reference.

  * `checkLets_other`: every other code is reported exactly when `check` reports it, so the theorems
    about `check` of the package hold for `checkLets`;
  * `let_resolves_content`, `let_resolves_tag`, `let_hidden`: sec-let-directive-scoping;
  * `let_assign_rejected`, `let_assign_content`, `let_assign_tag`, `let_bind_rejected`,
    `let_bind_content`, `let_bind_tag`: legacy.let.constant;
  * `lets_accepted`, `ons_accepted`: the acceptance of legacy.let.syntax and legacy.on.syntax for
    `checkLets`.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Command
import SvelteStatic.Pkg91AnnexBLegacy01Let
import SvelteStatic.Pkg91AnnexBLegacy01Accept

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore SvelteStatic.A11y SvelteStatic.Rows Pkg15Components02

/-! ## The scopes -/

/-- Whether a form is that of a component element (sec-component-elements, Annex B). -/
def componentForm (f : ElementForm) : Bool :=
  f == .component || f == .special .component || f == .special .self

/-- Whether an ancestor is a component element without a `slot` attribute: its `let:` directives
    declare in the scope of its default slot content (sec-let-directive-scoping). -/
def Slotless : Anc → Bool
  | .element form _ names => componentForm form && !names.contains "slot"
  | .block _ => false

/-- Whether a start tag with these names of attributes (`attrNames`) is for a named slot: it has a
    `slot` attribute that is not `slot="default"` (legacy.slot.attribute). -/
def namedSlot (names : List String) : Bool :=
  names.contains "slot" && !names.contains defaultSlotMark

/-- Whether an ancestor is an element for a named slot (`namedSlot`). -/
def Slotted : Anc → Bool
  | .element _ _ names => namedSlot names
  | .block _ => false

/-- The scope chain without the `let:` bindings of its innermost scope, if `hide` holds. -/
def hideLets (hide : Bool) : Env → Env
  | [] => []
  | fr :: env =>
    if hide then { fr with bindings := fr.bindings.filter (·.form != .letDirective) } :: env
    else fr :: env

/-- The scope chain `env` of a fragment with the enclosing constructs `anc`, where the content of an
    element for a named slot does not see the `let:` bindings of the component whose child
    it is (sec-let-directive-scoping). Every enclosing construct has one scope in the chain. -/
def slotEnv : List Anc → Env → Env
  | a :: b :: anc, fr :: env => fr :: slotEnv (b :: anc) (hideLets (Slotted a && Slotless b) env)
  | _, env => env

/-- The `let:` bindings that the start tag of an element sees (sec-let-directive-scoping): those of
    the element itself, unless it is a component without a `slot` attribute. -/
def tagLets (st : JsStatic) (e : Element) : List Binding :=
  if componentForm e.form && !hasSlotAttr e.attributes then [] else letBindings st .lets e.attributes

/-- The scope chain of the tags of a node of the fragment `v` (sec-let-directive-scoping). -/
def nodeEnv (st : JsStatic) (v : FragVisit) (n : Node) : Env :=
  let env := slotEnv v.ancestors v.env
  match n with
  | .element e =>
    { kind := .lets, bindings := tagLets st e } ::
      hideLets (namedSlot (attrNames e.attributes) && v.ancestors.head?.any Slotless) env
  | _ => env

/-- The references of the JavaScript fragments of the template, in the scopes of `nodeEnv`. -/
def templateRefs (syn : JsSyntax) (st : JsStatic) (c : Component) : List RefOcc :=
  (fragVisits st c).flatMap (fun v => v.nodes.flatMap (fun n =>
    (nodeFrags st (nodeEnv st v n) v.ancestors n).flatMap (fun f =>
      (syn.references f.js).map (fun r => ⟨r, f⟩))))

/-- The codes of the rules of sec-assignments-early-errors and of `bind:` expressions that depend on
    the binding that a name denotes. `Ctx.checkAssignments` and `Ctx.checkBinds` are the only rules
    of `check` that report them. -/
def ScopeCode (code : Code) : Bool :=
  code == .constant_assignment || code == .constant_binding ||
  code == .each_item_invalid_assignment || code == .snippet_parameter_assignment ||
  code == .bind_invalid_value || code == .bind_group_invalid_snippet_parameter

/-- The rules of assignments (`Ctx.checkAssignments`) for the references of the scripts and for
    `templateRefs`. -/
def assignDiags (x : Ctx) : List Diagnostic :=
  ({ x with refs := x.refs.filter (·.occ.place != .template) ++ templateRefs x.syn x.st x.c } :
    Ctx).checkAssignments

/-- The context `x` with the node `n` of the fragment `v` alone, in the scope of `nodeEnv`. -/
def nodeCtx (x : Ctx) (v : FragVisit) (n : Node) : Ctx :=
  { x with visits := [{ v with nodes := [n], env := nodeEnv x.st v n }] }

/-- The rules of `bind:` directives (`Ctx.checkBinds`), each in the scope of its start tag. -/
def bindDiags (x : Ctx) : List Diagnostic :=
  x.visits.flatMap (fun v => v.nodes.flatMap (fun n => (nodeCtx x v n).checkBinds))

/-- The diagnostics of a component: `check`, with the codes that depend on what an assigned name
    denotes computed in the scopes of sec-let-directive-scoping. -/
def checkLets (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    List Diagnostic :=
  (check syn st o c).filter (fun d => !ScopeCode d.code) ++
    bindDiags (mkCtx syn st o c) ++ assignDiags (mkCtx syn st o c)

/-! ## The other codes -/

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

theorem assignCode_scope {x : Ctx} {bind : Bool} {b : Binding} {code : Code}
    (h : x.assignCode bind b = some code) : ScopeCode code = true := by
  unfold Ctx.assignCode at h
  split at h
  · cases h; rfl
  split at h
  · cases bind <;> (cases h; rfl)
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  · cases h

theorem assignDiags_scope {x : Ctx} {D : Diagnostic} (h : D ∈ assignDiags x) :
    ScopeCode D.code = true := by
  obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
  split at h
  · obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨code, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact assignCode_scope hc
  · cases h

/-- **Every code that does not depend on the scope of an assigned name** (`bind:` expressions that
    are wrong in themselves are reported by both functions) is reported by `checkLets` exactly
    when `check` reports it. The codes of all the other clauses of the package are such codes. -/
theorem checkLets_other {D : Diagnostic} (hs : ScopeCode D.code = false)
    (hb : D.code ≠ .bind_invalid_expression ∧ D.code ≠ .bind_invalid_parens ∧
      D.code ≠ .bind_group_invalid_expression) :
    D ∈ checkLets syn st o c ↔ D ∈ check syn st o c := by
  have hbind : D ∉ bindDiags (mkCtx syn st o c) := by
    intro h
    obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, _, h⟩ := List.mem_flatMap.mp h
    unfold Ctx.checkBinds at h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    have one : ∀ {code sp}, D ∈ [diag code sp] → D.code = code := by
      intro code sp h; rw [List.mem_singleton.mp h]; rfl
    split at h
    · exact hb.1 (one h)
    · cases h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact hb.2.1 (one h)
        · split at h
          · exact hb.1 (one h)
          · cases h
      · split at h
        · exact hb.2.2 (one h)
        · cases h
    · rcases List.mem_append.mp h with h | h <;> split at h
      · exact hb.1 (one h)
      · cases h
      · exact hb.2.2 (one h)
      · cases h
    · exact hb.1 (one h)
    · split at h
      · rw [one h] at hs; cases hs
      · cases h
    · split at h
      · obtain ⟨code, hc, rfl⟩ := List.mem_map.mp h
        rw [Option.mem_toList] at hc
        have := assignCode_scope hc
        rw [show (diag code _).code = code from rfl, this] at hs; cases hs
      · split at h
        · rw [one h] at hs; cases hs
        · cases h
  have hassign : D ∉ assignDiags (mkCtx syn st o c) := fun h => by
    rw [assignDiags_scope h] at hs; cases hs
  simp only [checkLets, List.mem_append, List.mem_filter, hbind, hassign, or_false, hs,
    Bool.not_false, and_true]

/-- **scope.assign.const in the scopes of sec-let-directive-scoping, both directions**: an error of
    the rules of assignments is reported at a span exactly when a reference of a script, or of the
    template in the scope of `nodeEnv`, is assigned there and denotes a binding with that code. -/
theorem mem_assignDiags {x : Ctx} {D : Diagnostic} :
    D ∈ assignDiags x ↔ ∃ r, (r ∈ x.refs ∧ r.occ.place ≠ .template ∨ r ∈ templateRefs x.syn x.st x.c) ∧
      (r.ref.role = .assign ∨ r.ref.role = .update) ∧
      ∃ b code, r.binding = some b ∧ x.assignCode false b = some code ∧ D = diag code r.ref.span := by
  have hrole : ∀ a b : RefRole, (a == b) = true ↔ a = b := by
    intro a b; cases a <;> cases b <;> decide
  have hplace : ∀ a : Place, (a != .template) = true ↔ a ≠ .template := by
    intro a; cases a <;> decide
  unfold assignDiags Ctx.checkAssignments
  simp only [List.mem_filterMap, List.mem_append, List.mem_filter, hplace]
  refine exists_congr fun r => and_congr Iff.rfl ?_
  simp only [Bool.or_eq_true, hrole]
  constructor
  · intro h
    split at h
    · rename_i hr
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨code, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hr, b, code, hb, hc, rfl⟩
    · cases h
  · rintro ⟨hr, b, code, hb, hc, rfl⟩
    rw [ite_eq_left hr, hb]
    exact congrArg (Option.map _) hc

end

/-! ## sec-let-directive-scoping -/

/-- An attribute `slot="default"`. -/
def DefaultSlotAttr (a : Attribute) : Prop :=
  a.name = "slot" ∧ ∃ q raw sp, a.value = .chunks q [.text raw "default" sp]

theorem isDefaultText_iff (v : AttrValue) :
    isDefaultText v = true ↔ ∃ q raw sp, v = .chunks q [.text raw "default" sp] := by
  unfold isDefaultText
  split
  · simp
  · rename_i h
    constructor
    · intro h; cases h
    · rintro ⟨q, raw, sp, rfl⟩; exact absurd rfl (h _ _ _ _)

theorem contains_slot (items : List AttrItem) :
    (attrNames items).contains "slot" = hasSlotAttr items := by
  rw [Bool.eq_iff_iff]
  simp only [attrNames, hasSlotAttr, List.contains_iff_mem, List.mem_append, List.mem_filterMap,
    List.any_eq_true]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · cases i with
      | «attribute» a => exact ⟨_, hi, by simpa using h⟩
      | _ => cases h
    · cases i with
      | «attribute» a =>
        dsimp only at h
        split at h
        · exact absurd (Option.some.inj h) (by decide)
        · cases h
      | _ => cases h
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» a => exact .inl ⟨_, hi, by simpa using h⟩
    | _ => cases h

/-- **Which start tags are for a named slot** (legacy.slot.attribute): those with a `slot` attribute
    but without `slot="default"`. The hypothesis holds for every source text: the name of an
    attribute does not contain `=`. -/
theorem namedSlot_iff {items : List AttrItem}
    (hn : ∀ a, AttrItem.attribute a ∈ items → a.name ≠ defaultSlotMark) :
    namedSlot (attrNames items) = true ↔ hasSlotAttr items = true ∧
      ∀ a, AttrItem.attribute a ∈ items → ¬ DefaultSlotAttr a := by
  unfold namedSlot
  rw [Bool.and_eq_true, contains_slot, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem]
  refine and_congr Iff.rfl ?_
  simp only [attrNames, List.mem_append, List.mem_filterMap, not_or]
  constructor
  · rintro ⟨_, h⟩ a ha ⟨h1, h2⟩
    exact h ⟨_, ha, ite_eq_left (by rw [Bool.and_eq_true, (isDefaultText_iff _).mpr h2]; simp [h1])⟩
  · intro h
    constructor
    · rintro ⟨i, hi, h'⟩
      cases i with
      | «attribute» a => exact hn a hi (Option.some.inj h')
      | _ => cases h'
    · rintro ⟨i, hi, h'⟩
      cases i with
      | «attribute» a =>
        dsimp only at h'
        split at h'
        · rename_i hc
          rw [Bool.and_eq_true, isDefaultText_iff] at hc
          exact h a hi ⟨by simpa using hc.1, hc.2⟩
        · cases h'
      | _ => cases h'

theorem componentForm_iff (e : Element) : componentForm e.form = true ↔ ComponentLike e := by
  unfold componentForm ComponentLike; simp only [Bool.or_eq_true, form_beq, or_assoc]

/-- The names of the `let:` directives of `e` are declared for its default slot content only: `e`
    is a component element without a `slot` attribute. -/
def DefaultOnly (e : Element) : Prop := ComponentLike e ∧ hasSlotAttr e.attributes = false

theorem slotless_iff (e : Element) :
    Slotless (.element e.form e.name (attrNames e.attributes)) = true ↔ DefaultOnly e := by
  unfold DefaultOnly
  change (componentForm e.form && !(attrNames e.attributes).contains "slot") = true ↔ _
  rw [contains_slot, Bool.and_eq_true, componentForm_iff, Bool.not_eq_true']

/-- A child of an element is for a named slot of it: it has a `slot` attribute other than
    `slot="default"` (`namedSlot_iff`). -/
def SlottedNode : Node → Prop
  | .element e => namedSlot (attrNames e.attributes) = true
  | _ => False

/-- The innermost scope of a fragment stays in `slotEnv`. -/
theorem slotEnv_head (anc : List Anc) (fr : Frame) (env : Env) :
    ∃ env', slotEnv anc (fr :: env) = fr :: env' := by
  unfold slotEnv
  split
  · rename_i h; cases h; exact ⟨_, rfl⟩
  · exact ⟨env, rfl⟩

theorem tagLets_form {st : JsStatic} {e : Element} {b : Binding} (h : b ∈ tagLets st e) :
    b.form = .letDirective := by
  unfold tagLets at h
  split at h
  · cases h
  · exact letBindings_form h

/-- A name that denotes a `let:` binding in the chain does so with the scope of a start tag in
    front. -/
theorem resolve_tag {st : JsStatic} {env : Env} {n : String} {b : Binding}
    (h : resolve env n = some b) (hb : b.form = .letDirective) (e : Element) :
    ∃ b', resolve ({ kind := .lets, bindings := tagLets st e } :: env) n = some b' ∧
      b'.form = .letDirective := by
  unfold resolve
  cases hl : Frame.lookup { kind := .lets, bindings := tagLets st e } n with
  | none => exact ⟨b, h, hb⟩
  | some b' => exact ⟨b', rfl, tagLets_form (st := st) (e := e) (List.mem_of_find?_eq_some hl)⟩

/-- The content of `e` sees the name `n` of a `let:` directive of `e`: `e` is a component element, or
    its content does not declare the name itself (scope.fragment). -/
def LetsVisible (st : JsStatic) (e : Element) (n : String) : Prop :=
  isComponentForm e.form = true ∨ ∀ b ∈ fragDecls st .fragment e.children, b.name ≠ n

/-- **sec-let-directive-scoping, the content**: in the tags of every node of the content of an
    element, a name that a `let:` directive of the element declares denotes a `let:` binding,
    whatever the enclosing scopes declare; except, if the element is a component without a `slot`
    attribute, in the children for named slots (a child with `slot="default"` sees the name). On
    an element that is not a component, the content is a scope inside that of the `let:` bindings,
    so there the content must not declare the name (`hc`). -/
theorem let_resolves_content {st : JsStatic} {e : Element} {v : FragVisit} (hv : ContentOf st e v)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_) {n : String}
    (hn : Declares st d n) (hc : LetsVisible st e n) {nd : Node}
    (hs : DefaultOnly e → ¬ SlottedNode nd) :
    ∃ b, resolve (nodeEnv st v nd) n = some b ∧ b.form = .letDirective := by
  obtain ⟨_, _, ⟨anc, hanc⟩, env, henv⟩ := hv
  obtain ⟨b', hl, hform⟩ : ∃ b', (contentFrame st e.form e.attributes e.children).lookup n =
      some b' ∧ b'.form = .letDirective := by
    have key : ∀ k, ∃ b', (letBindings st k e.attributes).find? (fun b => b.name == n) = some b' := by
      intro k
      obtain ⟨b, hb, hbn⟩ := declares_mem (k := k) hd hk hn
      refine Option.isSome_iff_exists.mp ?_
      rw [List.find?_isSome]; exact ⟨b, hb, by simp [hbn]⟩
    unfold contentFrame Frame.lookup plainFrame
    split
    · obtain ⟨b', hb'⟩ := key .fragment
      refine ⟨b', ?_, letBindings_form (List.mem_of_find?_eq_some hb')⟩
      dsimp only; rw [List.find?_append, hb']; rfl
    · rename_i hf
      obtain ⟨b', hb'⟩ := key .lets
      refine ⟨b', ?_, letBindings_form (List.mem_of_find?_eq_some hb')⟩
      have hnone : (fragDecls st .fragment e.children).find? (fun b => b.name == n) = none := by
        rw [List.find?_eq_none]
        intro b hb h
        exact (hc.resolve_left hf) b hb (by simpa using h)
      dsimp only; rw [List.find?_append, hnone, hb']; rfl
  obtain ⟨env', henv'⟩ := slotEnv_head v.ancestors
    (contentFrame st e.form e.attributes e.children) env
  have hr : resolve (slotEnv v.ancestors v.env) n = some b' := by
    rw [henv, henv']; unfold resolve; rw [hl]
  cases nd with
  | element e' =>
    have hh : (namedSlot (attrNames e'.attributes) && v.ancestors.head?.any Slotless) = false := by
      rw [hanc, ← Bool.not_eq_true, Bool.and_eq_true]
      rintro ⟨h1, h2⟩
      exact hs ((slotless_iff e).mp h2) h1
    have : nodeEnv st v (.element e') = { kind := .lets, bindings := tagLets st e' } ::
        slotEnv v.ancestors v.env := by
      unfold nodeEnv; dsimp only
      rw [hh, henv, henv']; rfl
    rw [this]
    exact resolve_tag hr hform e'
  | _ => exact ⟨b', hr, hform⟩

/-- **sec-let-directive-scoping, "so that its own attributes … can use it"**: in the start tag of an
    element that is not a component without a `slot` attribute, a name that a `let:` directive of
    the element declares denotes that binding, whatever the enclosing scopes declare. -/
theorem let_resolves_tag {st : JsStatic} {e : Element} (hs : ¬ DefaultOnly e) (v : FragVisit)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_) {n : String}
    (hn : Declares st d n) :
    ∃ b, resolve (nodeEnv st v (.element e)) n = some b ∧ b.form = .letDirective := by
  obtain ⟨b, hb, hbn⟩ := declares_mem hd hk hn
  have ht : tagLets st e = letBindings st .lets e.attributes := by
    unfold tagLets
    refine ite_eq_right fun h => hs ?_
    rw [Bool.and_eq_true, componentForm_iff, Bool.not_eq_true'] at h
    exact h
  rw [← ht] at hb
  have hf : ((tagLets st e).find? (fun b => b.name == n)).isSome := by
    rw [List.find?_isSome]; exact ⟨b, hb, by simp [hbn]⟩
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hf
  refine ⟨b', ?_, tagLets_form (List.mem_of_find?_eq_some hb')⟩
  unfold nodeEnv resolve
  rw [show Frame.lookup { kind := .lets, bindings := tagLets st e } n = some b' from hb']

/-- **sec-let-directive-scoping, "in the scope of the default slot content"**: the start tag of a
    child for a named slot of a component without a `slot` attribute sees none of the `let:`
    bindings of the component: its chain is that of its own `let:` directives, the content of the
    component without the `let:` bindings, and the scopes around the component. -/
theorem let_hidden {st : JsStatic} {e : Element} {v : FragVisit} (hv : ContentOf st e v)
    (he : DefaultOnly e) {e' : Element} 
    (hs : namedSlot (attrNames e'.attributes) = true) :
    ∃ fr env, nodeEnv st v (.element e') =
        { kind := .lets, bindings := tagLets st e' } :: fr :: env ∧
      ∀ b, b ∈ fr.bindings ↔ b ∈ letBindings st .fragment e.attributes ++ fragDecls st .fragment e.children ∧
        b.form ≠ .letDirective := by
  obtain ⟨_, _, ⟨anc, hanc⟩, env, henv⟩ := hv
  obtain ⟨env', henv'⟩ := slotEnv_head v.ancestors
    (contentFrame st e.form e.attributes e.children) env
  have hne : ∀ f : BindingForm, (f != .letDirective) = true ↔ f ≠ .letDirective := by
    intro f; cases f <;> decide
  refine ⟨{ kind := .fragment, bindings := (letBindings st .fragment e.attributes ++
    fragDecls st .fragment e.children).filter (·.form != .letDirective) }, env', ?_, fun b => ?_⟩
  rotate_left
  · exact List.mem_filter.trans (and_congr Iff.rfl (hne _))
  · have hcf : contentFrame st e.form e.attributes e.children =
        plainFrame st .fragment (letBindings st .fragment e.attributes) e.children :=
      ite_eq_left ((componentForm_iff e).mpr he.1)
    rw [hcf] at henv henv'
    unfold nodeEnv; dsimp only
    have h1 : v.ancestors.head?.any Slotless = true := by rw [hanc]; exact (slotless_iff e).mpr he
    rw [hs, h1, henv, henv']
    rfl

/-- On a component without a `slot` attribute the start tag does not see its own `let:` bindings. -/
theorem let_not_in_tag (st : JsStatic) {e : Element} (h : DefaultOnly e) : tagLets st e = [] :=
  ite_eq_left (by rw [Bool.and_eq_true, componentForm_iff, Bool.not_eq_true']; exact h)

/-! ## legacy.let.constant -/

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **legacy.let.constant, assignments**: an assignment or update, in any fragment of the template
    at any depth, of a name that denotes a binding of a `let:` directive there is
    `constant_assignment`, in either mode. -/
theorem let_assign_rejected {r : RefOcc} (hr : r ∈ templateRefs syn st c)
    (hrole : r.ref.role = .assign ∨ r.ref.role = .update) {b : Binding} (hb : r.binding = some b)
    (hf : b.form = .letDirective) : diag .constant_assignment r.ref.span ∈ checkLets syn st o c := by
  refine List.mem_append_right _ (mem_assignDiags.mpr ⟨r, .inr hr, hrole, b, _, hb, ?_, rfl⟩)
  unfold Ctx.assignCode Ctx.isLetPropsId Ctx.constantForm
  simp only [hf]
  rw [ite_eq_right (by intro h; rw [Bool.and_eq_true] at h; exact absurd h.2 (by
    rw [Bool.and_eq_true]; rintro ⟨h, _⟩; revert h; decide))]
  rfl

theorem mem_templateRefs {v : FragVisit} (hv : v ∈ fragVisits st c) {nd : Node} (hn : nd ∈ v.nodes)
    {f : FragOcc} (hf : f ∈ nodeFrags st (nodeEnv st v nd) v.ancestors nd) {r : JsReference}
    (hr : r ∈ syn.references f.js) : (⟨r, f⟩ : RefOcc) ∈ templateRefs syn st c :=
  List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨nd, hn, List.mem_flatMap.mpr ⟨f, hf,
    List.mem_map.mpr ⟨r, hr, rfl⟩⟩⟩⟩

/-- **legacy.let.constant, assignments in the content**: in the tags of a node of the content of
    any element of the template, assigning a name that a `let:` directive of the element declares
    is `constant_assignment`, in either mode; except in the children for named slots of a component
    without a `slot` attribute, which do not see the name (`let_hidden`). The name must mean the same
    in the fragment as at the node: the context and the key of an each block, the pattern of an
    await clause and the parameters of a snippet have a scope that may declare it again. -/
theorem let_assign_content {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_) :
    ∃ v ∈ fragVisits st c, ContentOf st e v ∧
      ∀ nd ∈ e.children, (DefaultOnly e → ¬ SlottedNode nd) →
        ∀ f ∈ nodeFrags st (nodeEnv st v nd) v.ancestors nd,
        ∀ r ∈ syn.references f.js, r.role = .assign ∨ r.role = .update → Declares st d r.name →
          LetsVisible st e r.name → resolve f.env r.name = resolve (nodeEnv st v nd) r.name →
          diag .constant_assignment r.span ∈ checkLets syn st o c := by
  obtain ⟨v, hv, hc⟩ := content_visit st he
  refine ⟨v, hv, hc, fun nd hn hs f hf r hr hrole hdec hvis henv => ?_⟩
  obtain ⟨b, hb, hform⟩ := let_resolves_content hc hd hk hdec hvis hs
  exact let_assign_rejected syn st o c (mem_templateRefs syn st c hv (hc.2.1 ▸ hn) hf hr) hrole
    (henv.trans hb) hform

/-- The fragments of an item in any scope have the same code. -/
theorem attrFrags_code {i : AttrItem} {f : FragOcc} (hf : f ∈ attrFrags [] [] i) (env : Env)
    (anc : List Anc) : ∃ g ∈ attrFrags env anc i, g.js = f.js ∧ g.env = env := by
  have hjs : (attrFrags env anc i).map (·.js) = (attrFrags [] [] i).map (·.js) := by
    unfold attrFrags
    split
    · simp
    · rfl
    · split <;> simp
    · rfl
  have h : f.js ∈ (attrFrags env anc i).map (·.js) := by
    rw [hjs]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hj⟩ := List.mem_map.mp h
  exact ⟨g, hg, hj, (attrFrags_env _ _ i g hg).2⟩

/-- **legacy.let.constant, assignments in the start tag**: an assignment, in an item of the start
    tag of an element, of a name that a `let:` directive of the same element declares is
    `constant_assignment`, in either mode, unless the element is a component without a `slot`
    attribute, whose start tag does not see the name. -/
theorem let_assign_tag {e : Element} (he : InTemplate c e) (hs : ¬ DefaultOnly e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_) {i : AttrItem}
    (hi : i ∈ e.attributes) {f : FragOcc} (hf : f ∈ attrFrags [] [] i) {r : JsReference}
    (hr : r ∈ syn.references f.js) (hrole : r.role = .assign ∨ r.role = .update)
    (hdec : Declares st d r.name) : diag .constant_assignment r.span ∈ checkLets syn st o c := by
  obtain ⟨v, hv, hm⟩ := (mem_fragVisits_iff st c e).mpr he
  obtain ⟨b, hb, hform⟩ := let_resolves_tag hs v hd hk hdec
  obtain ⟨g, hg, hj, henv⟩ := attrFrags_code hf (nodeEnv st v (.element e)) v.ancestors
  exact let_assign_rejected syn st o c (r := ⟨r, g⟩) (mem_templateRefs syn st c hv hm
    (List.mem_flatMap.mpr ⟨i, hi, hg⟩) (by rw [hj]; exact hr)) hrole
    (by unfold RefOcc.binding; rw [henv]; exact hb) hform

/-- **legacy.let.constant, bindings**: a `bind:` directive, at any depth of the template, of a name
    that denotes a binding of a `let:` directive in its start tag is `constant_binding`, in either
    mode. -/
theorem let_bind_rejected {v : FragVisit} (hv : v ∈ fragVisits st c) {e : Element}
    (he : Node.element e ∈ v.nodes) {bd : Directive} (hbd : .directive bd ∈ e.attributes)
    (hbk : bd.kind = .bind) {n : String} {isp : Span} (hn : BindsName syn bd n isp) {b : Binding}
    (hb : resolve (nodeEnv st v (.element e)) n = some b) (hform : b.form = .letDirective) :
    diag .constant_binding isp ∈ checkLets syn st o c := by
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv,
    List.mem_flatMap.mpr ⟨_, he, ?_⟩⟩))
  unfold Ctx.checkBinds
  refine List.mem_flatMap.mpr ⟨⟨bd, nodeEnv st v (.element e), v.ancestors, e⟩, ?_, ?_⟩
  · unfold Ctx.binds
    refine List.mem_flatMap.mpr ⟨_, List.mem_singleton.mpr rfl, List.mem_flatMap.mpr
      ⟨_, List.mem_singleton.mpr rfl, ?_⟩⟩
    exact List.mem_filterMap.mpr ⟨_, hbd, ite_eq_left ((kind_beq _ _).mpr hbk)⟩
  · have ht : (nodeCtx (mkCtx syn st o c) v (.element e)).bindTarget bd = .ident n isp :=
      bindsName_target hn
    simp only [ht, hb]
    rw [assignCode_bind_constant _ b (by rw [hform]; rfl)]
    exact List.mem_singleton.mpr rfl

/-- **legacy.let.constant, bindings in the content**: a `bind:` directive, on a child of an element,
    of a name that a `let:` directive of the element declares is `constant_binding`; except in the
    children for named slots of a component without a `slot` attribute. -/
theorem let_bind_content {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_) {e' : Element}
    (he' : Node.element e' ∈ e.children) 
    (hs : DefaultOnly e → namedSlot (attrNames e'.attributes) = false)
    {bd : Directive} (hbd : .directive bd ∈ e'.attributes) (hbk : bd.kind = .bind) {n : String}
    {isp : Span} (hn : BindsName syn bd n isp) (hdec : Declares st d n) (hvis : LetsVisible st e n) :
    diag .constant_binding isp ∈ checkLets syn st o c := by
  obtain ⟨v, hv, hc⟩ := content_visit st he
  obtain ⟨b, hb, hform⟩ := let_resolves_content hc hd hk hdec hvis (nd := .element e')
    (fun h h' => by rw [SlottedNode, hs h] at h'; cases h')
  exact let_bind_rejected syn st o c hv (hc.2.1 ▸ he') hbd hbk hn hb hform

/-- **legacy.let.constant, bindings in the start tag**: the same for a `bind:` directive next to the
    `let:` directive (`<input slot="s" let:x bind:value={x}>`), unless the element is a component
    without a `slot` attribute. -/
theorem let_bind_tag {e : Element} (he : InTemplate c e) (hs : ¬ DefaultOnly e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_) {bd : Directive}
    (hbd : .directive bd ∈ e.attributes) (hbk : bd.kind = .bind) {n : String} {isp : Span}
    (hn : BindsName syn bd n isp) (hdec : Declares st d n) :
    diag .constant_binding isp ∈ checkLets syn st o c := by
  obtain ⟨v, hv, hm⟩ := (mem_fragVisits_iff st c e).mpr he
  obtain ⟨b, hb, hform⟩ := let_resolves_tag hs v hd hk hdec
  exact let_bind_rejected syn st o c hv hm hbd hbk hn hb hform
end

/-! ## Acceptance -/

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site} {src : String} {ts : Bool}
  {e : Element}

/-- No item of the start tag of `e` assigns a name that a `let:` directive declares for the start tag
    (such an assignment is legacy.let.constant, `let_assign_tag`). -/
def KeepsLets (syn : JsSyntax) (st : JsStatic) (e : Element) : Prop :=
  ∀ i ∈ e.attributes, ∀ f ∈ attrFrags [] [] i, ∀ r ∈ syn.references f.js, r.role ≠ .read →
    ∀ b ∈ tagLets st e, b.name ≠ r.name

/-- On a component whose template is one plain element, the rules of assignments and of `bind:`
    directives report nothing. -/
theorem site_scoped (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hk : KeepsLets syn st e) :
    bindDiags (mkCtx syn st o (p.component src ts e)) = [] ∧
      assignDiags (mkCtx syn st o (p.component src ts e)) = [] := by
  constructor
  · unfold bindDiags
    refine flatMap_nil fun v hv => flatMap_nil fun n hn => ?_
    have hb : (nodeCtx (mkCtx syn st o (p.component src ts e)) v n).binds = [] := by
      unfold Ctx.binds nodeCtx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases n with
      | element e' =>
        refine filterMap_nil fun i hi => ?_
        cases i with
        | directive d =>
          refine ite_eq_right fun h => ?_
          exact (site_quiet he hp).binds v hv e' hn d hi ((kind_beq _ _).mp h)
        | _ => rfl
      | _ => rfl
    unfold Ctx.checkBinds; rw [hb]; rfl
  · rw [List.eq_nil_iff_forall_not_mem]
    intro D hD
    obtain ⟨r, hr, hrole, b, code, hb, _⟩ := mem_assignDiags.mp hD
    have hne : r.ref.role ≠ .read := by rcases hrole with h | h <;> rw [h] <;> intro h <;> cases h
    suffices h : r.binding = none by rw [h] at hb; cases hb
    rcases hr with ⟨hr, _⟩ | hr
    · exact (site_ref he hp hr).2
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨n, hn, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp hr
      cases site_visit he.children hv with
      | content h => rw [h] at hn; cases hn
      | block _ _ h hres _ ha =>
        rw [h] at hn; cases List.mem_singleton.mp hn
        cases List.mem_singleton.mp hf
        change resolve (slotEnv v.ancestors v.env) rf.name = none
        rw [ha]; exact hres _
      | element _ h ha hres _ =>
        rw [h] at hn; cases List.mem_singleton.mp hn
        obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
        obtain ⟨⟨g, hg, hj⟩, henv, _⟩ := attrFrags_js hf
        have hl := hk i hi g hg rf (by rw [hj]; exact hrf) hne
        have he' : nodeEnv st v (.element e) =
            { kind := .lets, bindings := tagLets st e } :: v.env := by
          have h1 : slotEnv v.ancestors v.env = v.env := by rw [ha]; cases p <;> rfl
          have h2 : v.ancestors.head?.any Slotless = false := by rw [ha]; cases p <;> rfl
          unfold nodeEnv; dsimp only
          rw [h1, h2, Bool.and_false]
          cases v.env <;> rfl
        have hlook : Frame.lookup { kind := .lets, bindings := tagLets st e } rf.name = none := by
          unfold Frame.lookup
          rw [List.find?_eq_none]
          intro b hb; simpa using hl b hb
        change resolve f.env rf.name = none
        rw [henv]
        change resolve (nodeEnv st v (.element e)) rf.name = none
        rw [he']
        unfold resolve; rw [hlook]; exact hres _

theorem same_errors (he : PlainElement syn st e) (hp : p.Plain syn st src)
    (hk : KeepsLets syn st e)
    (hc : ∀ D ∈ check syn st o (p.component src ts e), D.severity = .error →
      ScopeCode D.code = false) :
    errors (checkLets syn st o (p.component src ts e)) = [] ↔
      errors (check syn st o (p.component src ts e)) = [] := by
  obtain ⟨h1, h2⟩ := site_scoped syn st o (ts := ts) he hp hk
  unfold checkLets errors
  rw [h1, h2, List.append_nil, List.append_nil, List.filter_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro h D hD hs
    exact h D (List.mem_filter.mpr ⟨hD, by rw [hc D hD (by simpa using hs)]; rfl⟩) hs
  · exact fun h D hD => h D (List.mem_filter.mp hD).1

variable {l r : List AttrItem} {d : Directive}

/-- **legacy.on.syntax, acceptance, for `checkLets`**: `on_accepted`. -/
theorem ons_accepted (hk : d.kind = .on)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : OnElement p.ancestors e) (hb : Accepted p (withItems e (l ++ r)))
    (hev : NoEvents (l ++ r)) (hkeep : KeepsLets syn st (withItems e (l ++ .directive d :: r))) :
    errors (checkLets syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      d.name ≠ "" ∧ (∀ v, d.value = some v → ¬ ContainsText v) ∧
        (RegularLike e → ¬ UnknownModifier d.modifiers ∧ ¬ PassiveConflict d.modifiers) ∧
        (ComponentLike e → d.modifiers = [] ∨ d.modifiers = ["once"]) :=
  (same_errors syn st o he hp hkeep fun D hD hs => by
    cases (on_check syn st o hk he hp hf hb hev hs).mp hD <;> rfl).trans
    (on_accepted syn st o hk he hp hf hb hev)

/-- **legacy.let.syntax, acceptance, for `checkLets`**: `let_accepted`, when no item of the start
    tag assigns a name that is a constant there. -/
theorem lets_accepted (hk : d.kind = .let_)
    (he : PlainElement syn st (withItems e (l ++ .directive d :: r))) (hp : p.Plain syn st src)
    (hf : LetElement p.ancestors e) (hb : Accepted p (withItems e (l ++ r)))
    (hev : NoEvents (l ++ r)) (hkeep : KeepsLets syn st (withItems e (l ++ .directive d :: r))) :
    errors (checkLets syn st o (p.component src ts (withItems e (l ++ .directive d :: r)))) = [] ↔
      d.name ≠ "" ∧ ∀ v, d.value = some v → ¬ ContainsText v :=
  (same_errors syn st o he hp hkeep fun D hD hs => by
    cases (let_check syn st o hk he hp hf hb hev hs).mp hD <;> rfl).trans
    (let_accepted syn st o hk he hp hf hb hev)
end

/-! ## The command -/

/-- The output of `check-lets` for one input (the form of the output of `check`). -/
def runLetsCheck (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  return Lean.Json.mkObj
    [("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics", Lean.Json.arr
       ((checkLets syn st i.options i.component).map Diagnostic.toJson).toArray)]

/-- The subcommand `check-lets`. -/
def checkLetsCommand : Command where
  name := "check-lets"
  summary := "check, with the rules of assignments and bind: directives in the scopes of let: " ++
    "directives, sec-let-directive-scoping (input: an array of inputs of check)"
  run j := match j with
    | .arr xs => return Lean.Json.arr (← xs.mapM runLetsCheck)
    | _ => runLetsCheck j

end SvelteStatic.Pkg91AnnexBLegacy01
