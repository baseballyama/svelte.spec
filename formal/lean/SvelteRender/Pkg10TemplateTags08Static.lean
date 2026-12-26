/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: the static side of the package.

  * `nonReactive`, `nonReactiveCallee`: the syntactic rule of render.nullish. Whether the callee of a render
    tag is an identifier that denotes a non-reactive binding: `nonReactiveCallee_iff`. In legacy mode it uses
    IsLegacyState (sec-islegacystate, `legacyState`).
  * `instance_export_accepted` (snippet.export.instance): an export specifier of the instance script is no
    error, whatever the snippet that it names references.

  The scopes, the bindings and the runes are those of the static model (SvelteStatic).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteStatic.Pkg15Components03
import SvelteStatic.Pkg01SourceText03Snippet
import SvelteRender.Tiny

namespace SvelteRender.Pkg10TemplateTags08.Static

open SvelteCore SvelteStatic
open SvelteStatic.Pkg15Components03 (reactiveBinding reactiveRune reactiveRune_false)

set_option autoImplicit false

/-! ## Legacy mode -/

section
variable (x : Ctx)

/-- Whether a list of references has one that denotes `b`. -/
def denotes (b : Binding) (rs : List RefOcc) : Bool := rs.any (·.binding.any (sameBinding b))

/-- Whether `b` is mutated (sec-islegacystate step 4.b): it is the root of the target of an assignment or
    update expression that is a member expression, or of a `bind:` directive with a member expression. -/
def mutated (b : Binding) : Bool :=
  denotes b (x.refs.filter (·.ref.role == .mutate)) ||
  x.binds.any (fun bo => match x.bindTarget bo.d with
    | .member (some (n, _)) => (resolve bo.env n).any (sameBinding b)
    | _ => false)

/-- Whether `b` has a reference in the template (sec-islegacystate step 3.a). -/
def inTemplate (b : Binding) : Bool := denotes b (x.refs.filter (·.occ.place == .template))

/-- Whether `b` has a reference in a reactive statement (sec-islegacystate step 3.b). -/
def inStatement (b : Binding) : Bool := x.reactiveStatements.any fun code => denotes b (x.stmtRefs code)

/-- Whether `b` is implicitly declared by a reactive statement (sec-legacy-reactive-implicit). -/
def implicit (b : Binding) : Bool := (implicitBindings x.st x.c).any (sameBinding b)

/-- Whether `b` is a prop of a legacy component (sec-legacy-props): a variable of the instance script declared
    with `let` or `var` that is exported, by its declaration or by an export specifier. -/
def legacyProp (b : Binding) : Bool :=
  b.scope == .instance && (b.form == .let_ || b.form == .var_) &&
    (b.exported || x.instItems.any fun
      | .exportNamed specs none _ => specs.any (fun s => s.localName == b.name && !s.typeOnly)
      | _ => false)

/-- The each blocks of the template, each with the scope around it. -/
def eachBlocks : List (EachBlock × SvelteStatic.Env) :=
  x.visits.flatMap fun v => v.nodes.filterMap fun | .eachBlock b => some (b, v.env) | _ => none

/-- The context bindings of an each block (sec-legacy-each-item-assignment). -/
def contextBindings (b : EachBlock) : List Binding := (eachFrame x.st b).bindings.filter (·.form == .eachItem)

/-- The bindings that the collection expression of an each block references. -/
def collectionBindings (b : EachBlock) : List Binding :=
  (x.refs.filter fun r => r.occ.place == .template && r.occ.js == b.expression).filterMap (·.binding)

/-- The bindings that Add visits after `b` (sec-eachcollectionbindings step 2.c): the dependencies of the last
    reactive statement whose body assigns `b`, for an implicitly declared `b`. -/
def follow (b : Binding) : List Binding :=
  if implicit x b then
    match (x.instItems.filterMap fun
      | .labeled "$" body code => if (x.st.boundNames body).any (·.name == b.name) then some code else none
      | _ => none).getLast? with
    | some code => (x.dependencies code).filterMap (resolve (instanceScopeEnv x.st x.c))
    | none => []
  else []

/-- Add (sec-eachcollectionbindings step 2), for each binding of a list: at most `fuel` bindings are visited. -/
def addAll : Nat → List Binding → List Binding → List Binding
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, b :: bs, acc => if acc.any (sameBinding b) then addAll n bs acc
      else addAll n (follow x b ++ bs) (acc ++ [b])

/-- EachCollectionBindings (sec-eachcollectionbindings). Each reference and each implicit declaration is
    visited at most once for each of the statements. -/
def eachCollectionBindings (b : EachBlock) : List Binding :=
  let start := (collectionBindings x b).filter (·.form != .function_)
  addAll x (start.length + (x.refs.length + 1) * (x.refs.length + 1)) start []

/-- IsLegacyState (sec-islegacystate), with the store names of store.sub.legacy-reassigned-let. -/
def legacyState (b : Binding) : Bool :=
  -- step 2: a prop, an implicit declaration and an import are not legacy state
  b.scope == .instance && !legacyProp x b && !implicit x b && b.form != .import_ && b.form != .typeImport &&
    -- step 3
    ((x.reassigned b && (inTemplate x b || inStatement x b)) ||
    -- step 4
      ((b.form == .let_ || b.form == .var_ || b.form == .const_) && (eachBlocks x).any fun (e, _) =>
        -- step 4.a
        ((contextBindings x e).any x.reassigned && (collectionBindings x e).any (sameBinding b)) ||
        -- step 4.b
        ((contextBindings x e).any (mutated x) && (eachCollectionBindings x e).any (sameBinding b)))) ||
  (b.form == .let_ && x.reassigned b && isStoreSubscription x.syn x.st x.opts x.c ("$" ++ b.name))

/-- Whether a variable of a script of a legacy component is reactive (Annex B): a prop, implicitly declared by a
    reactive statement, or legacy state. -/
def legacyReactive (b : Binding) : Bool := legacyProp x b || implicit x b || legacyState x b

/-! ## Non-reactive bindings -/

/-- Whether a binding is non-reactive (render.nullish). `dr` is the parameter of `reactiveBinding`: whether the
    name declared at a position belongs to a declarator of a declaration tag with a rune that makes it
    reactive. -/
def nonReactive (dr : Span → Bool) (b : Binding) : Bool :=
  !reactiveBinding x.syn x.c dr b &&
    (x.runes || !(b.form == .var_ || b.form == .let_ || b.form == .const_) || !legacyReactive x b) &&
    (x.runes || !(b.form == .function_ || b.form == .class_) || !legacyState x b)

/-- The **non-reactive bindings** of render.nullish, one constructor for each kind: the name of a snippet block,
    an import, a function declaration, a class declaration, and a variable of a script or of a declaration tag
    that is declared without a rune that creates reactive state or reads props. In legacy mode, such a
    variable of a script is one only if it is not reactive (`legacyReactive`), and a function or class
    declaration only if it is not legacy state (sec-islegacystate). -/
inductive NonReactive (dr : Span → Bool) (b : Binding) : Prop where
  | snippet : b.form = .snippet → NonReactive dr b
  | «import» : b.form = .import_ ∨ b.form = .typeImport → NonReactive dr b
  | function : b.form = .function_ → (x.runes = false → legacyState x b = false) → NonReactive dr b
  | «class» : b.form = .class_ → (x.runes = false → legacyState x b = false) → NonReactive dr b
  | «variable» : b.form = .var_ ∨ b.form = .let_ ∨ b.form = .const_ →
      (∀ r, bindingRune x.syn x.c b = some r → r ≠ .state ∧ r ≠ .stateRaw ∧ r ≠ .derived ∧ r ≠ .derivedBy ∧
        r ≠ .props) →
      (x.runes = false → legacyReactive x b = false) → NonReactive dr b
  | declaration : b.form = .declLet ∨ b.form = .declConst → dr b.span = false → NonReactive dr b

theorem nonReactive_iff (dr : Span → Bool) (b : Binding) : nonReactive x dr b = true ↔ NonReactive x dr b := by
  unfold nonReactive
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', SvelteStatic.Pkg15Components03.reactive_iff]
  constructor
  · rintro ⟨⟨h, h2⟩, h3⟩
    cases h with
    | «import» h => exact .import h
    | function h => exact .function h fun hr => by simpa [hr, h] using h3
    | «class» h => exact .class h fun hr => by simpa [hr, h] using h3
    | snippet h => exact .snippet h
    | declaration h h' => exact .declaration h h'
    | «variable» h h' =>
      refine .variable h h' fun hr => ?_
      have : (b.form == .var_ || b.form == .let_ || b.form == .const_) = true := by
        rcases h with h | h | h <;> simp [h]
      simpa [hr, this] using h2
  · intro h
    cases h with
    | «import» h => exact ⟨⟨.import h, by rcases h with h | h <;> simp [h]⟩, by rcases h with h | h <;> simp [h]⟩
    | function h h2 =>
      refine ⟨⟨.function h, by simp [h]⟩, ?_⟩
      cases hr : x.runes
      · simp [h2 hr]
      · simp
    | «class» h h2 =>
      refine ⟨⟨.class h, by simp [h]⟩, ?_⟩
      cases hr : x.runes
      · simp [h2 hr]
      · simp
    | snippet h => exact ⟨⟨.snippet h, by simp [h]⟩, by simp [h]⟩
    | declaration h h' => exact ⟨⟨.declaration h h', by rcases h with h | h <;> simp [h]⟩, by rcases h with h | h <;> simp [h]⟩
    | «variable» h h' h2 =>
      refine ⟨⟨.variable h h', ?_⟩, by rcases h with h | h | h <;> simp [h]⟩
      cases hr : x.runes
      · simp [h2 hr]
      · simp

/-- Whether the callee `f` of a render tag in the scope `env` is an identifier that denotes a non-reactive
    binding. -/
def nonReactiveCallee (dr : Span → Bool) (env : SvelteStatic.Env) (f : SvelteRender.Tiny.TE) : Bool := match f with
  | .var n => (resolve env n).any (nonReactive x dr)
  | _ => false

/-- **[render.nullish]**, the syntactic rule: the callee is an identifier (`f = .var n`), it resolves in the scope
    of the tag (sec-resolvebinding), and its binding is non-reactive (`NonReactive`). No other callee
    counts, whatever its value is or was. -/
theorem nonReactiveCallee_iff (dr : Span → Bool) (env : SvelteStatic.Env) (f : SvelteRender.Tiny.TE) :
    nonReactiveCallee x dr env f = true ↔
      ∃ n b, f = .var n ∧ resolve env n = some b ∧ NonReactive x dr b := by
  unfold nonReactiveCallee
  constructor
  · intro h
    split at h
    · rename_i n
      cases h1 : resolve env n with
      | none => rw [h1] at h; cases h
      | some b =>
        rw [h1, Option.any_some] at h
        exact ⟨n, b, rfl, h1, (nonReactive_iff x dr b).mp h⟩
    · cases h
  · rintro ⟨n, b, rfl, h1, h2⟩
    simp only [h1, Option.any_some]
    exact (nonReactive_iff x dr b).mpr h2

/-- The answer for the render tag at the position `sp` with the callee `f`: the scope of the tag is that of the
    fragment that contains it (sec-scope-tree). -/
def answer (dr : Span → Bool) (sp : Span) (f : SvelteRender.Tiny.TE) : Bool :=
  x.visits.any fun v => v.nodes.any (fun | .renderTag t => t.span == sp | _ => false) &&
    nonReactiveCallee x dr v.env f

/-- **[render.nullish]** for the render tags of a component: `answer`, which the translation of a component gives
    to `renderNd`, says whether the callee is an identifier that denotes a non-reactive binding in the
    scope of a fragment with a render tag at this position. -/
theorem answer_iff (dr : Span → Bool) (sp : Span) (f : SvelteRender.Tiny.TE) :
    answer x dr sp f = true ↔ ∃ v ∈ x.visits, (∃ t, Node.renderTag t ∈ v.nodes ∧ t.span = sp) ∧
      ∃ n b, f = .var n ∧ resolve v.env n = some b ∧ NonReactive x dr b := by
  unfold answer
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [Bool.and_eq_true, List.any_eq_true, nonReactiveCallee_iff] at h
    obtain ⟨⟨nd, hn, h1⟩, h2⟩ := h
    split at h1
    · rename_i t
      exact ⟨v, hv, ⟨t, hn, by simpa using h1⟩, h2⟩
    · cases h1
  · rintro ⟨v, hv, ⟨t, hn, h1⟩, h2⟩
    refine ⟨v, hv, ?_⟩
    rw [Bool.and_eq_true, List.any_eq_true, nonReactiveCallee_iff]
    exact ⟨⟨_, hn, by simpa using h1⟩, h2⟩

/-- **[render.nullish]**, the callees that the requirement names as those with `invalid_snippet`: a callee that
    is no identifier (for example a member expression); a name that resolves to no binding (a global); a
    variable declared with `$state`, `$state.raw`, `$derived`, `$derived.by` or `$props` in runes mode; the
    item and the index of an each block, a const tag, a parameter of a snippet, the value of an await block;
    in legacy mode a reactive variable, and a function or class declaration that is legacy state. -/
theorem reactive_callees (dr : Span → Bool) (env : SvelteStatic.Env) (f : SvelteRender.Tiny.TE)
    (h : (∀ n, f ≠ .var n) ∨ (∃ n, f = .var n ∧ resolve env n = none) ∨
      ∃ n b, f = .var n ∧ resolve env n = some b ∧
        ((b.form = .var_ ∨ b.form = .let_ ∨ b.form = .const_) ∧
            (∃ r, bindingRune x.syn x.c b = some r ∧
              (r = .state ∨ r = .stateRaw ∨ r = .derived ∨ r = .derivedBy ∨ r = .props)) ∨
          (b.form = .eachItem ∨ b.form = .eachIndex ∨ b.form = .constTag ∨ b.form = .snippetParam ∨
            b.form = .thenValue ∨ b.form = .catchError) ∨
          (b.form = .declLet ∨ b.form = .declConst) ∧ dr b.span = true ∨
          (b.form = .var_ ∨ b.form = .let_ ∨ b.form = .const_) ∧ x.runes = false ∧ legacyReactive x b = true ∨
          (b.form = .function_ ∨ b.form = .class_) ∧ x.runes = false ∧ legacyState x b = true)) :
    nonReactiveCallee x dr env f = false := by
  rw [← Bool.not_eq_true, nonReactiveCallee_iff]
  rintro ⟨n, b, rfl, h1, h2⟩
  rcases h with h | ⟨n', h, h3⟩ | ⟨n', b', h, h3, h4⟩
  · exact h n rfl
  · cases h; rw [h1] at h3; cases h3
  · cases h; rw [h1] at h3; cases h3
    rcases h4 with ⟨h5, r, h6, h7⟩ | h5 | ⟨h5, h6⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
    · cases h2 with
      | «variable» _ h8 _ =>
        obtain ⟨a1, a2, a3, a4, a5⟩ := h8 r h6
        rcases h7 with h | h | h | h | h <;> contradiction
      | «import» h => rcases h with h | h <;> rw [h] at h5 <;> simp at h5
      | declaration h _ => rcases h with h | h <;> rw [h] at h5 <;> simp at h5
      | snippet h | function h _ | «class» h _ => rw [h] at h5; simp at h5
    · cases h2 with
      | «variable» h _ _ => rcases h with h | h | h <;> rw [h] at h5 <;> simp at h5
      | «import» h | declaration h _ => rcases h with h | h <;> rw [h] at h5 <;> simp at h5
      | snippet h | function h _ | «class» h _ => rw [h] at h5; simp at h5
    · cases h2 with
      | declaration _ h => rw [h6] at h; cases h
      | «variable» h _ _ => rcases h with h | h | h <;> rw [h] at h5 <;> simp at h5
      | «import» h => rcases h with h | h <;> rw [h] at h5 <;> simp at h5
      | snippet h | function h _ | «class» h _ => rw [h] at h5; simp at h5
    · cases h2 with
      | «variable» _ _ h => rw [h h6] at h7; cases h7
      | «import» h | declaration h _ => rcases h with h | h <;> rw [h] at h5 <;> simp at h5
      | snippet h | function h _ | «class» h _ => rw [h] at h5; simp at h5
    · cases h2 with
      | function _ h | «class» _ h => rw [h h6] at h7; cases h7
      | «variable» h _ _ => rcases h with h | h | h <;> rw [h] at h5 <;> simp at h5
      | «import» h | declaration h _ => rcases h with h | h <;> rw [h] at h5 <;> simp at h5
      | snippet h => rw [h] at h5; simp at h5

end

/-! ## Export specifiers of the instance script -/

open SvelteStatic.Unified SvelteStatic.Pkg01SourceText03 in
/-- **[snippet.export.instance]**, the early errors: an export specifier `s` of the instance script is accepted. The
    codes for export specifiers that name a snippet or nothing, `snippet_invalid_export` and
    `export_undefined`, are reported only at specifiers of the module script, so never at the position of
    `s`: also when `s` names a snippet of the template that references bindings of the instance
    (IsExportableSnippet is false, sec-isexportablesnippet). The positions of the two scripts of a component
    are disjoint (`hd`). -/
theorem instance_export_accepted (u : UInput) (c : Component) (s : ExportSpecifier)
    (hd : ∀ m, ModuleSpecifier c m → m.span ≠ s.span) :
    ¬ ReportedAt u c .snippet_invalid_export s.span ∧ ¬ ReportedAt u c .export_undefined s.span := by
  constructor
  · intro h
    obtain ⟨m, h1, h2, _⟩ := (snippet_iff u c s.span).mp h
    exact hd m h1 h2
  · intro h
    obtain ⟨m, h1, h2, _⟩ := (undefined_iff u c s.span).mp h
    exact hd m h1 h2

end SvelteRender.Pkg10TemplateTags08.Static
