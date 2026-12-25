/-
  Annex D.3 (SvelteStatic), package 10-template-tags-04: the hypotheses of the theorems of the
  package can be satisfied together. Every example applies a theorem, so that it also shows what
  the theorem decides. The spans are positions in an abbreviated text; the oracles `syn` and `st`
  are those of the examples of package 03-scoping-01.
-/
import SvelteStatic.Pkg10TemplateTags04Scope
import SvelteStatic.Pkg10TemplateTags04Exports
import SvelteStatic.Pkg10TemplateTags04Command
import SvelteStatic.Pkg03Scoping01Examples
import SvelteStatic.Pkg03Scoping03Examples
import SvelteStatic.Pkg01SourceText03Examples

namespace SvelteStatic.Pkg10TemplateTags04.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg03Scoping01
open SvelteStatic.Pkg03Scoping01.Examples (syn st tag pat stm ex accepted_of refTag)

/-! ## Scopes: `declaration_scope`, `snippet_not_outside`, `snippet_prop_scope` -/

/-- `<div>{let d}{d}</div>` (decl.scope). -/
def div : Element := ⟨.regular, "div", ⟨11, 14⟩, [],
  [.declarationTag ⟨pat .pattern 20 "d", ⟨19, 22⟩⟩, tag 23 "d"], .selfClosing, ⟨10, 30⟩⟩
/-- `{#snippet p()}{/snippet}`, a snippet prop (snippet.props.named-scope). -/
def prop : SnippetBlock := ⟨⟨"p", ⟨41, 42⟩⟩, none, pat .parameters 43 "", [], ⟨40, 50⟩⟩
/-- `<Foo>{#snippet p()}{/snippet}{p}</Foo>` (snippet.props.named-scope). -/
def foo : Element := ⟨.component, "Foo", ⟨36, 39⟩, [], [.snippetBlock prop, tag 51 "p"],
  .selfClosing, ⟨35, 60⟩⟩
/-- `<script module>let d; p;</script>`, the two elements, and `{d}{p}` after them. -/
def comp : Component := ⟨"", false,
  [⟨⟨0, 9⟩, [⟨"module", none, ⟨0, 1⟩⟩], ⟨.program, ⟨1, 8⟩, ""⟩,
    [.variableDecl .let_ [⟨pat .pattern 2 "d", [⟨"d", ⟨2, 3⟩⟩], none⟩] false (stm 1 ""),
     .statement (stm 5 "p")]⟩], [], [],
  [.element div, .element foo, tag 61 "d", tag 62 "p"]⟩

theorem acc : Accepted syn st {} comp := accepted_of (by decide +kernel)
theorem dist : DistinctDeclarations st comp := by decide +kernel
theorem in_div : Node.element div ∈ (rootScoped st comp).nodes := by simp [rootScoped, comp]
theorem in_foo : Node.element foo ∈ (rootScoped st comp).nodes := by simp [rootScoped, comp]

theorem no_prefix {E : Env} {P : Frame → Prop} : ∀ pre, E = pre ++ E → ∀ f ∈ pre, P f := by
  intro pre hp f hf
  have := congrArg List.length hp
  simp only [List.length_append] at this
  have : pre = [] := List.length_eq_zero_iff.mp (by omega)
  subst this; cases hf

/-- decl.scope: `{d}` in the element is the declaration of the tag; `{d}` outside is the variable of
    the module script. -/
example : Reported syn st {} comp "d" ⟨23, 24⟩ (some (binds .declLet .fragment ⟨"d", ⟨20, 21⟩⟩)) ∧
    Reported syn st {} comp "d" ⟨61, 62⟩ (some (binds .let_ .module ⟨"d", ⟨2, 3⟩⟩)) := by
  have h := declaration_scope (syn := syn) (o := {}) dist (inTemplate_root st comp) in_div
    (t := ⟨pat .pattern 20 "d", ⟨19, 22⟩⟩) (by simp [div]) (i := ⟨"d", ⟨20, 21⟩⟩)
    (by simp [st, pat])
  refine ⟨h.1 acc _ _ _ (.refl _) (refTag (a := 23) (x := "d") (by simp [div])) no_prefix, ?_⟩
  have h' := (h.2.2.2 _ _ _ _ (inTemplate_root st comp) h.2.2.1
    (refTag (a := 61) (x := "d") (by simp [rootScoped, comp]))).1
  have hr : resolve (rootScoped st comp).env "d" = some (binds .let_ .module ⟨"d", ⟨2, 3⟩⟩) := by
    decide +kernel
  rw [hr] at h'; exact h'

/-- snippet.scope.not-outside, snippet.props.named-scope: `{p}` in the content of the component
    element is the snippet prop; `{p}` outside is a global. -/
example : Reported syn st {} comp "p" ⟨51, 52⟩ (some (binds .snippet .fragment prop.name)) ∧
    Reported syn st {} comp "p" ⟨62, 63⟩ none := by
  have h := snippet_prop_scope (syn := syn) (o := {}) dist (inTemplate_root st comp) in_foo
    (s := prop) (by simp [foo])
  refine ⟨h.1 acc _ _ _ (.refl _) (refTag (a := 51) (x := "p") (by simp [foo])) no_prefix, ?_⟩
  have h' := ((snippet_not_outside (syn := syn) (o := {}) dist (inTemplate_root st comp) in_foo
    (.element foo) (s := prop) (by simp [foo])).2.2 _ _ _ _ (inTemplate_root st comp) h.2.2.2.1
    (refTag (a := 62) (x := "p") (by simp [rootScoped, comp])) content_not_key).1
  have hr : resolve (rootScoped st comp).env "p" = none := by decide +kernel
  rw [hr] at h'; exact h'

/-! ## Duplicates -/

/-- `{#snippet a(b)}{let b}{/snippet}{#snippet a(b)}{let b}{/snippet}` and `let a` in the instance
    script (snippet.duplicate). -/
def dup (i : Nat) : SnippetBlock := ⟨⟨"a", ⟨i, i + 1⟩⟩, none, pat .parameters (i + 2) "b",
  [.declarationTag ⟨pat .pattern (i + 4) "b", ⟨i + 3, i + 6⟩⟩], ⟨i, i + 8⟩⟩
/-- The component of the duplicates. -/
def compDup : Component := ⟨"", false,
  [⟨⟨0, 9⟩, [], ⟨.program, ⟨1, 8⟩, ""⟩,
    [.variableDecl .let_ [⟨pat .pattern 2 "a", [⟨"a", ⟨2, 3⟩⟩], none⟩] false (stm 1 "")]⟩], [], [],
  [.snippetBlock (dup 20), .snippetBlock (dup 40)]⟩

/-- `same_name_duplicate`, `parameter_duplicate` and `namespace_duplicate` report the second
    snippet, the declaration tag of the body and the first snippet. -/
example : diag .declaration_duplicate ⟨40, 41⟩ ∈ check syn st {} compDup ∧
    diag .declaration_duplicate ⟨24, 25⟩ ∈ check syn st {} compDup ∧
    diag .declaration_duplicate ⟨20, 21⟩ ∈ check syn st {} compDup :=
  ⟨same_name_duplicate (inTemplate_root st compDup) (l₁ := []) (l₂ := []) (l₃ := []) rfl rfl,
    parameter_duplicate (inTemplate_root st compDup) (s := dup 20) (by simp [rootScoped, compDup])
      (i := ⟨"b", ⟨22, 23⟩⟩) (j := ⟨"b", ⟨24, 25⟩⟩) (by simp [st, dup, pat])
      (.inr (.inl ⟨⟨pat .pattern 24 "b", ⟨23, 26⟩⟩, by simp [dup], by simp [st, pat]⟩)) rfl,
    namespace_duplicate (s := dup 20) (by simp [compDup])
      (b := binds .let_ .instance ⟨"a", ⟨2, 3⟩⟩) (by decide +kernel) rfl⟩

theorem dup_dist : DistinctDeclarations st compDup := by decide +kernel

/-- `snippet_duplicate_iff`: the second snippet `a` is reported for the first one. -/
example : diag .declaration_duplicate ⟨40, 41⟩ ∈ check syn st {} compDup :=
  (snippet_duplicate_iff (s := dup 40) (l₁ := [binds .snippet .template ⟨"a", ⟨20, 21⟩⟩]) (l₂ := [])
    dup_dist (inTemplate_root st compDup) rfl rfl (apart_sound (by decide +kernel))).mpr (.inl ⟨_, .head _, rfl, rfl⟩)

/-- `snippet_scope_duplicate_iff`: the parameter `b` is accepted, and the declaration `b` of the
    body is reported for it. -/
example : diag .declaration_duplicate ⟨22, 23⟩ ∉ check syn st {} compDup ∧
    diag .declaration_duplicate ⟨24, 25⟩ ∈ check syn st {} compDup := by
  have h := snippet_scope_duplicate_iff (syn := syn) (o := {}) dup_dist (inTemplate_root st compDup)
    (s := dup 20) (by simp [rootScoped, compDup])
  refine ⟨fun hx => ?_, (h.2 [] (binds .declLet .snippet ⟨"b", ⟨24, 25⟩⟩) [] (by decide +kernel)
    (apart_sound (by decide +kernel))).mpr (.inl ⟨⟨"b", ⟨22, 23⟩⟩, by simp [st, dup, pat], rfl⟩)⟩
  obtain ⟨_, hm, _⟩ := (h.1 [] ⟨"b", ⟨22, 23⟩⟩ [] (by simp [st, dup, pat])
    (apart_sound (by decide +kernel))).mp hx
  cases hm

/-! ## Exports -/

section Exports
open SvelteStatic.Pkg01SourceText03 SvelteStatic.Pkg01SourceText03.Examples

/-- The component with `export { s, a as b, nope };` in the module script and the snippet `a` of the
    examples of package 01-source-text-03. -/
def xcomp : Component := Pkg01SourceText03.Examples.comp [locals] []
/-- Its syntax oracle. -/
abbrev xsyn := ((input trees true).ctx xcomp).syn
/-- Its static oracle. -/
abbrev xst := ((input trees true).ctx xcomp).st

theorem xacc : Accepted xsyn xst {} xcomp := accepted_of (by decide +kernel)
theorem xspec : ModuleSpecifier xcomp (spec "a" "b" 70) :=
  ⟨_, _, .head _, .tail _ (.head _), rfl⟩

/-- `export_valid`: the specifier `a as b` exports the snippet `a`, and only this, as `b`. -/
example : ∀ e, ("b", e) ∈ componentExports xsyn xst xcomp ↔
    e = .binding (binds .snippet .module snippetA.name) :=
  (export_valid (input trees true) xcomp xspec (t := snippetA) List.mem_cons_self rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) xacc
    (specifier_unique (by decide +kernel) xspec) (by decide +kernel)).2.2

end Exports

/-- `<script module>s; g;</script><script>let t;</script>{#snippet s()}{t}{/snippet}
    {#snippet g()}{/snippet}{#snippet u()}{s}{/snippet}` (snippet.export.invalid,
    snippet.export.module-visible). -/
def bad (n : String) (i : Nat) (b : Fragment) : SnippetBlock :=
  ⟨⟨n, ⟨i, i + 1⟩⟩, none, pat .parameters (i + 2) "", b, ⟨i, i + 8⟩⟩
/-- The component of the invalid exports. -/
def compBad : Component := ⟨"", false,
  [⟨⟨0, 9⟩, [⟨"module", none, ⟨0, 1⟩⟩], ⟨.program, ⟨1, 8⟩, ""⟩,
     [.statement (stm 3 "s"), .statement (stm 5 "g")]⟩,
   ⟨⟨10, 19⟩, [], ⟨.program, ⟨11, 18⟩, ""⟩,
    [.variableDecl .let_ [⟨pat .pattern 12 "t", [⟨"t", ⟨12, 13⟩⟩], none⟩] false (stm 11 "")]⟩], [], [],
  [.snippetBlock (bad "s" 20 [tag 24 "t"]), .snippetBlock (bad "g" 30 []),
    .snippetBlock (bad "u" 40 [tag 44 "s"])]⟩

theorem bad_acc : Accepted syn st {} compBad := accepted_of (by decide +kernel)

/-- `not_exportable`, item 1, for `s`, and item 3 for `u`, which uses `s`. -/
theorem s_bad : snippetExportable syn st compBad (bad "s" 20 [tag 24 "t"]) = false := by
  have h : ((templateRefOccs syn st compBad).any (fun r => r.name == "t" &&
      (bad "s" 20 [tag 24 "t"]).span.contains r.ref.span &&
      decide (r.binding = some (binds .let_ .instance ⟨"t", ⟨12, 13⟩⟩)))) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact not_exportable (.inl ⟨r, _, ⟨hr, h.1.2⟩, h.2, by decide, by decide, by decide⟩)
example : snippetExportable syn st compBad (bad "u" 40 [tag 44 "s"]) = false := by
  have h : ((templateRefOccs syn st compBad).any (fun r => r.name == "s" &&
      (bad "u" 40 [tag 44 "s"]).span.contains r.ref.span &&
      decide (r.binding = some (binds .snippet .template ⟨"s", ⟨20, 21⟩⟩)))) = true := by
    decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact not_exportable (.inr (.inr ⟨_, ⟨r, _, ⟨hr, h.1.2⟩, h.2, by decide, by decide, rfl, rfl,
    rfl⟩, s_bad⟩))

/-- `module_visible`: `g` of the module script is the snippet; `s` is a global. -/
example : (∃ r ∈ refOccs syn st compBad, r.occ.place = .moduleScript ∧ r.name = "g" ∧
      r.binding = some (binds .snippet .module ⟨"g", ⟨30, 31⟩⟩)) ∧
    ∃ r ∈ refOccs syn st compBad, r.occ.place = .moduleScript ∧ r.name = "s" ∧ r.binding = none := by
  have h : ∀ n, n = "g" ∨ n = "s" → ∃ r ∈ refOccs syn st compBad, r.occ.place = .moduleScript ∧
      r.name = n := by
    intro n hn
    have h : ((refOccs syn st compBad).any (fun r => r.occ.place == .moduleScript && r.name == n)) =
        true := by rcases hn with rfl | rfl <;> decide +kernel
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨r, hr, by have := h.1; revert this; cases r.occ.place <;> decide, h.2⟩
  obtain ⟨r, hr, hp, hn⟩ := h "g" (.inl rfl)
  obtain ⟨r', hr', hp', hn'⟩ := h "s" (.inr rfl)
  refine ⟨⟨r, hr, hp, hn, (module_visible bad_acc hr hp).2.1 (hn ▸ by decide +kernel)
    (bad "g" 30 []) (by simp [compBad]) hn.symm (by decide +kernel) (by decide +kernel)⟩,
    r', hr', hp', hn', (module_visible bad_acc hr' hp').2.2.1 (hn' ▸ by decide +kernel) ?_⟩
  intro s hs hsn
  simp only [compBad, List.mem_cons, Node.snippetBlock.injEq, List.not_mem_nil, or_false] at hs
  rw [hn'] at hsn
  rcases hs with rfl | rfl | rfl
  · exact .inr s_bad
  · exact absurd hsn (by decide)
  · exact absurd hsn (by decide)

/-! ## Assignments -/

section Assignments
open SvelteStatic.Pkg03Scoping03 SvelteStatic.Pkg05DerivedEffects01

/-- `const d = $state(1)`, the declaration of a declaration tag. -/
def stateDecl : Es := .varDecl .const_ [.declarator (exI "d" 6) [.call (.ident "$state" ⟨10, 16⟩)
  [exOne 17] false ⟨10, 19⟩] ⟨6, 19⟩] ⟨0, 19⟩
/-- The trees of the fragments of `compA`, by their position. -/
def treeA (j : Js) : List Es :=
  match j.span.start with
  | 0 => [stateDecl]
  | 30 => [exI "d" 30]
  | 40 => [exI "k" 40]
  | 42 => [exOne 42]
  | 50 => [exI "k" 50]
  | 60 => [exSet (exI "k" 60) 60 65]
  | 70 => [exI "q" 70]
  | 80 => [exSet (exI "q" 80) 80 85]
  | _ => []
/-- `bind:value={x}` at `a`. -/
def bindA (a : Nat) : Directive := ⟨.bind, "value", [],
  some (.expression (exJs .expression a) false ⟨a, a + 1⟩), ⟨a + 2, a + 3⟩, ⟨a, a + 3⟩⟩
/-- `<input bind:value={x} />` at `a`. -/
def inputA (a : Nat) : Element := ⟨.regular, "input", ⟨a - 2, a - 1⟩, [.directive (bindA a)], [],
  .selfClosing, ⟨a - 3, a + 5⟩⟩
/-- `{#snippet s(q)}{q = 1}{/snippet}` -/
def snipA : SnippetBlock := ⟨⟨"s", ⟨68, 69⟩⟩, none, exJs .pattern 70,
  [.expressionTag ⟨exJs .expression 80, ⟨79, 86⟩⟩], ⟨67, 90⟩⟩
/-- `{const d = $state(1)}<input bind:value={d} />{@const k = 1}<input bind:value={k} />{k = 1}`
    and the snippet block. -/
def compA : Component := { exComp with
  scripts := []
  fragment := [.declarationTag ⟨exJs .program 0, ⟨0, 20⟩⟩, .element (inputA 30),
    .constTag ⟨exJs .pattern 40, exJs .expression 42, ⟨39, 44⟩⟩, .element (inputA 50),
    .expressionTag ⟨exJs .expression 60, ⟨59, 66⟩⟩, .snippetBlock snipA] }
/-- The result of `checkComponent`. -/
def diagsA : List UDiag := [⟨.base .constant_assignment, ⟨60, 61⟩⟩,
  ⟨.base .snippet_parameter_assignment, ⟨80, 81⟩⟩, ⟨.base .constant_binding, ⟨30, 31⟩⟩,
  ⟨.base .constant_binding, ⟨50, 51⟩⟩]

theorem runA : ∃ ds, checkComponent (exInput true) treeA compA = .ok ds ∧ ∀ d ∈ diagsA, d ∈ ds :=
  ⟨diagsA, by rfl, fun _ h => h⟩

/-- `const_declaration_binding` for a declaration tag initialized with `$state`
    (decl.const-binding). -/
example {ds : List UDiag} (h : checkComponent (exInput true) treeA compA = .ok ds) :
    ⟨.base .constant_binding, ⟨30, 31⟩⟩ ∈ ds :=
  (const_declaration_binding (m := "d") (n := "d") (b := ⟨6, 7⟩) h
    ⟨_, .here (.head _), _, _, .head _, _, _, .head _, .head _⟩ (denotes_of (by rfl))
    (e := inputA 30) (d := bindA 30) (.here (.tail _ (.head _))) (.head _) rfl
    (.inr ⟨_, _, rfl, rfl, .head _⟩) rfl).1

/-- `const_tag_constant` for the assignment and the binding (const.assignment). -/
theorem nameK : ConstTagName treeA compA "k" ⟨40, 41⟩ :=
  ⟨_, .here (.tail _ (.tail _ (.head _))), _, .head _, .head _⟩
example {ds : List UDiag} (h : checkComponent (exInput true) treeA compA = .ok ds) :
    ⟨.base .constant_binding, ⟨50, 51⟩⟩ ∈ ds ∧ ⟨.base .constant_assignment, ⟨60, 61⟩⟩ ∈ ds :=
  ⟨(const_tag_constant (n := "k") h nameK (denotes_of (by rfl))).2 (inputA 50) (bindA 50) _
    (.here (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) rfl (.inr ⟨_, _, rfl, rfl, .head _⟩) rfl,
  (const_tag_constant (n := "k") h nameK (denotes_of (by rfl))).1 (exI "k" 60)
    (template_assigns (n := .expressionTag ⟨exJs .expression 60, ⟨59, 66⟩⟩)
      (.here (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) .expression (.head _)
      ⟨_, _, .refl _ _, .inl ⟨_, _, _, rfl⟩⟩) .ident⟩

/-- `snippet_parameter_assigned` (snippet.parameter-assignment). -/
example {ds : List UDiag} (h : checkComponent (exInput true) treeA compA = .ok ds) :
    ⟨.base .snippet_parameter_assignment, ⟨80, 81⟩⟩ ∈ ds :=
  (snippet_parameter_assigned (n := "q") (m := "q") (b := ⟨70, 71⟩) h
    (.here (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (s := snipA) ⟨_, .head _, .head _⟩ (k := .expressionTag ⟨exJs .expression 80, ⟨79, 86⟩⟩)
    (.here (.head _))).1 _ _ .expr (exI "q" 80) false .expression (.head _)
    ⟨_, _, .refl _ _, .inl ⟨_, _, _, rfl⟩⟩ .ident (denotes_of (by rfl))

end Assignments

end SvelteStatic.Pkg10TemplateTags04.Examples
