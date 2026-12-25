/-
  Annex D.5 (SvelteStatic): the assignments that resolve inside one JavaScript fragment.

  `check` takes the free references of a fragment from the oracle (`JsSyntax.references`); it does
  not see an assignment to a constant that a nested scope of the same fragment declares, such as
  `function f() { const a = $derived(1); a = 2; }` (derived.override.const, scope.assign.const).
  The commands `check` and `check-codes` read the spans of these assignments from their input, and
  `check-es` computes them from the syntax trees (`localConstSpans`).
-/
import SvelteStatic.Checks
import SvelteStatic.EsScope

namespace SvelteStatic

open SvelteCore

/-- The diagnostics of the assignments `sps` to constants of nested scopes (scope.assign.const,
    scope.assign.import, derived.override.const). -/
def localConstDiags (sps : List Span) : List Diagnostic := sps.map (diag .constant_assignment)

theorem mem_localConstDiags {sps : List Span} {d : Diagnostic} :
    d ∈ localConstDiags sps ↔ d.code = .constant_assignment ∧ d.span ∈ sps := by
  obtain ⟨c, s⟩ := d
  simp only [localConstDiags, List.mem_map, diag, Diagnostic.mk.injEq]
  exact ⟨fun ⟨_, h, h1, h2⟩ => ⟨h1.symm, h2 ▸ h⟩, fun ⟨h1, h⟩ => ⟨s, h, h1.symm, rfl⟩⟩

namespace Es

/-- The assignments and updates of the analysis `A`, outside the heads of `for`-`in` and `for`-`of`
    statements (scope.assign.patterns), whose name resolves (sec-resolvebinding) to a `const`
    declaration of a nested scope. The declarations of the outermost scope are bindings of the
    component, which `check` resolves. -/
def localConstSpans (A : List Item) : List Span :=
  (refs A).filterMap fun r =>
    if (decide (r.role = .update) || (decide (r.role = .assign) && !r.head)) &&
        (r.resolved (decls A)).any (fun d => decide (d.form = .const_) && d.scope.tag != .outer) then
      some r.sp else none

/-- `localConstSpans` in terms of the references and declarations (derived.override.const,
    scope.assign.const). -/
theorem mem_localConstSpans {A : List Item} {sp : Span} :
    sp ∈ localConstSpans A ↔ ∃ r ∈ refs A, r.sp = sp ∧
      (r.role = .update ∨ (r.role = .assign ∧ r.head = false)) ∧
      ∃ d, r.resolved (decls A) = some d ∧ d.form = .const_ ∧ d.scope.tag ≠ .outer := by
  have ht : ∀ t : ScopeTag, (t != .outer) = true ↔ t ≠ .outer := by
    intro t; cases t <;> decide
  unfold localConstSpans
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.any_eq_true, ht]
  exact ⟨fun ⟨r, hr, ⟨h1, d, h2, h3, h4⟩, hs⟩ => ⟨r, hr, hs, h1, d, h2, h3, h4⟩,
    fun ⟨r, hr, hs, h1, d, h2, h3, h4⟩ => ⟨r, hr, ⟨h1, d, h2, h3, h4⟩, hs⟩⟩

end Es

end SvelteStatic
