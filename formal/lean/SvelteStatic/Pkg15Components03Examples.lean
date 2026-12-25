/-
  Annex D.3 (SvelteStatic), package 15-components-03: the hypotheses of the theorems of
  `Pkg15Components03.lean` and `Pkg15Components03Unresolved.lean` can be satisfied, on

    <script>let X = A; X = B;</script><X />

  in runes and in legacy mode, and on a component whose template is `<X />` alone.
-/
import SvelteStatic.Pkg15Components03Unresolved

namespace SvelteStatic.Pkg15Components03.Examples

open SvelteCore SvelteStatic.Pkg14ElementDirectives01
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainName Site)

/-- A fragment of JavaScript (sec-annex-d-core-javascript). -/
def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- The assignment `X = B` (state.warn.non-reactive-update). -/
def assign : Js := ⟨.statement, ⟨19, 24⟩, "X = B"⟩

/-- `<X />` (sec-component-elements-syntax). -/
def el : Element := ⟨.component, "X", ⟨35, 36⟩, [], [], .selfClosing, ⟨34, 40⟩⟩

/-- The component of the example (sec-component-structure). -/
def comp : Component where
  source := ""
  ts := false
  scripts := [⟨⟨0, 34⟩, [], js 8 25 "let X = A; X = B;",
    [.variableDecl .let_ [⟨js 12 13 "X", [⟨"X", ⟨12, 13⟩⟩], some (js 16 17 "A")⟩] false
      (js 8 18 "let X = A;"), .statement assign]⟩]
  styles := []
  options := []
  fragment := [.element el]

/-- The answers of the syntax oracle: the reference that the assignment makes
    (sec-annex-d-core-javascript). -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape _ := .other
  declarations _ := []
  references f := if f = assign then [⟨"X", ⟨19, 20⟩, .assign, 0, false⟩] else []
  topLevelAwait _ := false
  topLevel _ := []

/-- The answers of the static oracle (sec-annex-d-static-javascript). -/
def st : JsStatic where
  boundNames _ := []
  site _ := ⟨[], .root, false, false⟩

/-- The binding of `X` (sec-scopes). -/
def bX : Binding := ⟨"X", ⟨12, 13⟩, .let_, .instance, some (js 16 17 "A"), none, false⟩

/-- The scope of the element (sec-scope-tree). -/
theorem scope : ElementScope st comp el (rootEnv st comp) :=
  (elementScope_iff st comp el _).mp ⟨_, List.mem_cons_self, List.mem_singleton.mpr rfl, rfl⟩

theorem name_X : rootName "X" = "X" := by decide

theorem resolves : resolve (rootEnv st comp) (rootName el.name) = some bX := by decide +kernel

/-- `component_innermost` applies: the name denotes the variable of the script
    (component.name.capitalized). -/
example : ∃ r ∈ refOccs syn st comp, r.ref = ⟨rootName el.name, el.nameSpan, .read, 0, false⟩ ∧
    r.occ.env = rootEnv st comp ∧ r.binding = some bX :=
  (component_innermost syn st comp scope rfl (by decide) bX).mpr
    (resolve_innermost.mp resolves)

/-- `component_non_reactive` applies: the reassigned variable gives the warning, and by `let_static`
    the element is static (component.dynamic.static). -/
example : diag .non_reactive_update bX.span ∈ check syn st { runes := some true } comp :=
  component_non_reactive syn st { runes := some true } comp (by decide +kernel) scope rfl (by decide)
    resolves (.inl rfl) (by decide +kernel) (.inl (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

example : isDynamic syn st { runes := some true } comp (fun _ => false) (rootEnv st comp) "X" = false :=
  let_static syn st _ comp _ (by decide) (b := bX) (by decide +kernel) (.inl rfl) (by decide +kernel)

/-- `dynamic_legacy` applies to the same component in legacy mode (component.dynamic.legacy). -/
example : isDynamic syn st { runes := some false } comp (fun _ => true) (rootEnv st comp) "X" = false :=
  dynamic_legacy syn st _ comp (by decide +kernel) _ _ _

/-- An element with a dotted name on the same binding is dynamic in runes mode
    (sec-isdynamiccomponentelement). -/
example : isDynamic syn st { runes := some true } comp (fun _ => false) (rootEnv st comp) "X.a" = true := by
  decide +kernel

/-- The hypotheses of `name_parts` hold for `a.b.c` (component.name.dotted). -/
example : rootName "a.b.c" = "a" ∧ pathOf "a.b.c" = ["b", "c"] :=
  name_parts "a" ["b", "c"] (by decide) (by decide)

/-- `unresolved_accepted` applies to `<X />` alone (component.name.unresolved). -/
example : errors (check syn st {} (Site.top.component "" false el)) = [] :=
  (unresolved_accepted syn st {} (p := .top) trivial rfl (by decide)
    ⟨by decide +kernel, by decide⟩ rfl rfl).1

/-- `unresolved_harmless` applies to it, and `kept` removes the reference
    (component.name.unresolved). -/
example : ∃ r ∈ refOccs syn st (Site.top.component "" false el), harmless r = true ∧
    r ∉ kept (refOccs syn st (Site.top.component "" false el)) := by
  obtain ⟨_, env, h1, h2⟩ := unresolved_accepted syn st {} (p := .top) (src := "") (ts := false)
    (e := el) trivial rfl (by decide) ⟨by decide +kernel, by decide⟩ rfl rfl
  obtain ⟨r, hr, _, _, h⟩ := unresolved_harmless syn st _ h1 rfl (by decide) h2
    ⟨by decide +kernel, by decide⟩
  exact ⟨r, hr, h, fun hk => by have := (List.mem_filter.mp hk).2; rw [h] at this; cases this⟩

end SvelteStatic.Pkg15Components03.Examples
