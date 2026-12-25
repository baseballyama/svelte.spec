/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: the subcommand `scopes` of `svelte-model`
  (sec-annex-d-core-executable): what every reference of a component denotes.

  Input: one object, or an array of objects, with the fields of the input of `check-ext`:
  `component`, `syntax`, `static`, `options`, and `es` (the groups of ECMAScript syntax trees with
  their places). The declarations, the references and their scopes inside the scripts and
  expressions come from the analysis of the trees, not from the tables.

  Output: `references`, the list `componentTargets` (each reference with its name, span and
  place, and what it denotes: `inner`, a declaration inside its statement or expression,
  `outer`, a binding of the component with the kind of the scope that declares it, or
  `unresolved`); `errors`, the codes and spans of the errors that `check` reports on the same
  oracle; and `hypotheses`, the hypotheses of the theorems of the package about the positions of
  the input: `DistinctDeclarations`, `Apart` for every declaration of the template,
  `DistinctClasses`, and `covered`, that every fragment has its syntax tree.
-/
import SvelteStatic.Pkg03Scoping01Denote
import SvelteStatic.Pkg03Scoping01Declared
import SvelteStatic.Command

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-- `Apart` as evaluated by `scopes`. -/
def apart (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Bool :=
  (itemsOf (instanceScript c)).all (fun it => (itemBindings .module it).all (·.span != sp)) &&
    (fragOccs st c).all (fun f =>
      (syn.declarations f.js).all (fun b => !(decide (b.depth > 0)) || b.span != sp)) &&
    (classRefOccs syn st c).all (·.ref.span != sp)

theorem apart_sound {syn : JsSyntax} {st : JsStatic} {c : Component} {sp : Span}
    (h : apart syn st c sp = true) : Apart syn st c sp := by
  unfold apart at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun f hf b hb hd => ?_, h3⟩
  have := h2 f hf b hb
  simp only [hd, decide_true, Bool.not_true, Bool.false_eq_true, false_or, bne_iff_ne,
    ne_eq, Bool.or_eq_true] at this
  exact this

/-- The name of a derived constructor in the output (the last segment of its `Repr`). -/
def ctorName {α : Type} [Repr α] (a : α) : Lean.Json :=
  Lean.Json.str (((toString (repr a)).splitOn ".").getLastD "")

/-- The JSON form of what a reference denotes. -/
def Target.toJson : Target → List (String × Lean.Json)
  | .inner n sp f => [("target", "inner"), ("declared", Lean.Json.str n), ("at", Lean.toJson sp),
      ("form", ctorName f)]
  | .outer b => [("target", "outer"), ("declared", Lean.Json.str b.name), ("at", Lean.toJson b.span),
      ("form", ctorName b.form), ("scope", ctorName b.scope)]
  | .unresolved => [("target", "unresolved")]

/-- Every fragment of the component is in the syntax table and in a group of syntax trees, the
    premises of `fragTargets_iff` and `fragTargets_complete`; a parameter list without names (`()`)
    has no tree, and then no references. `componentTargets` leaves out no reference. -/
def covered (gs : List Group) (t : SyntaxTable) (st : JsStatic) (c : Component) : Bool :=
  (fragOccs st c).all (fun f => (f.js.kind == .parameters && (st.boundNames f.js).isEmpty &&
      ((deriveSyntax (analysed gs) t).toJsSyntax.references f.js).isEmpty) ||
    ((t.fragment? f.js).bind (fun e => groupFor (analysed gs) e.span)).isSome)

theorem covered_sound {gs : List Group} {t : SyntaxTable} {st : JsStatic} {c : Component}
    (h : covered gs t st c = true) {f : FragOcc} (hf : f ∈ fragOccs st c) :
    (deriveSyntax (analysed gs) t).toJsSyntax.references f.js = [] ∧ fragTargets gs t f = [] ∨
    ∃ e g A, t.fragment? f.js = some e ∧ groupFor (analysed gs) e.span = some (g, A) := by
  have h := List.all_eq_true.mp h f hf
  rw [Bool.or_eq_true] at h
  cases hb : (t.fragment? f.js).bind (fun e => groupFor (analysed gs) e.span) with
  | some x =>
    obtain ⟨e, he, hg⟩ := Option.bind_eq_some_iff.mp hb
    exact .inr ⟨e, x.1, x.2, he, hg⟩
  | none =>
    refine .inl ⟨?_, by unfold fragTargets; rw [hb]⟩
    rcases h with h | h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h; exact h.2
    · rw [hb] at h; cases h

/-- **The output of `scopes`** (scope.expr.scope, scope.resolution): on an input for which it
    prints that `covered` holds, the references with an outer or no target are those that `check`
    reads, with the bindings that `check` resolves them to. -/
theorem scopes_output {gs : List PlacedGroup} {t : SyntaxTable} {st : JsStatic} {c : Component}
    (h : covered (toGroups gs) t st c = true) (n : String) (sp : Span) (p : Place)
    (b : Option Binding) :
    (⟨n, sp, p, .ofBinding b⟩ : ScopeRef) ∈ componentTargets (toGroups gs) t st c ↔
      ∃ r ∈ refOccs (uSyn gs t) st c, r.name = n ∧ r.ref.span = sp ∧ r.occ.place = p ∧
        r.binding = b :=
  componentTargets_check (fun _ hf => covered_sound h hf) n sp p b

/-- The output of `scopes` for one input. -/
def runScopesOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List PlacedGroup ← match j.getObjVal? "es" with
    | .ok v => Lean.fromJson? v
    | .error _ => pure []
  let syn := uSyn gs i.«syntax»
  let st := uSt gs i.«syntax» i.«static»
  let refs := componentTargets (toGroups gs) i.«syntax» st i.component
  let errs := errors (check syn st i.options i.component)
  return Lean.Json.mkObj
    [("references", Lean.Json.arr (refs.map (fun r => Lean.Json.mkObj
      ([("name", Lean.Json.str r.name), ("span", Lean.toJson r.span), ("place", ctorName r.place)] ++
        r.target.toJson))).toArray),
     ("errors", Lean.Json.arr (errs.map Diagnostic.toJson).toArray),
     ("hypotheses", Lean.Json.mkObj
       [("distinctDeclarations", Lean.toJson (decide (DistinctDeclarations st i.component))),
        ("apart", Lean.toJson ((templateDeclSpans st i.component).all (apart syn st i.component))),
        ("covered", Lean.toJson (covered (toGroups gs) i.«syntax» st i.component)),
        ("distinctClasses", Lean.toJson (gs.all (fun g => decide (DistinctClasses g.roots))))])]

/-- The subcommand `scopes` (sec-annex-d-core-executable). -/
def scopesCommand : Command where
  name := "scopes"
  summary := "what every reference of a component denotes: the declaration that ResolveBinding " ++
    "gives, inside its expression or in the scopes of the component (input: the fields of " ++
    "check-ext, or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runScopesOne x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runScopesOne j

/-- The subcommands of `svelte-model` that this package provides. -/
def commands : List Command := [scopesCommand]

end SvelteStatic.Pkg03Scoping01
