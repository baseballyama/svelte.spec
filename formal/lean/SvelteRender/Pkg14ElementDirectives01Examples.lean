/-
  Annex D.6 (SvelteRender), package 14-element-directives-01: the hypotheses of the theorems of
  `Pkg14ElementDirectives01.lean` can be satisfied, with the oracle that the subcommand
  `directive-values` runs (`traceOracle`, which has the law `SeqLaw` by `traceLaw`).
-/
import SvelteRender.Pkg14ElementDirectives01Command

namespace SvelteRender.Pkg14ElementDirectives01.Examples

open SvelteCore SvelteRender.Tiny

/-- An expression fragment
    (sec-annex-d-core-javascript). -/
def js (t : String) : Js := ⟨.expression, ⟨0, 0⟩, t⟩

/-- `x, y` is a sequence expression with these operands; a comma inside brackets or a string
    literal is not the comma operator (use.sequence). -/
theorem shape_xy : traceSyntax.shape (js "x, y") = .sequence ([js "x"] ++ [js " y"]) := by decide

example : traceSyntax.shape (js "[x, ',']") = .other := by decide

/-- A scope with two values (use.sequence). -/
def sc : Scope TV := [("x", .val (.str "1")), ("y", .val (.str "2"))]

/-- The hypotheses of `seq_value` and what it gives: the first operand is evaluated without an
    exception, and the value of `x, y` is that of `y` (class.sequence, style.sequence). -/
example : traceCtx.eval sc (js "x, y") = traceCtx.eval sc (js " y") :=
  seq_value traceOracle traceLaw traceEnv sc shape_xy (h' := []) (by rfl)

/-- A context whose patterns bind the name `a` (use.name.scope). -/
def bindA : RCtx TV := { traceCtx with bind := fun _ _ v => .ok [("a", v)],
                                       bindParams := fun _ _ vs => .ok [("a", vs.headD .undef)],
                                       eval := fun _ _ => .ok (.str "const") }

/-- An outer binding named like the action (use.name.scope). -/
def outer : Scope TV := [("a", .val (.str "outer"))]

/-- The context of an each block, and not the outer binding, is the action `a.b` (use.name.scope). -/
example : ∃ s, itemScope bindA outer (some (js "a")) none (.str "item") 0 = .ok s ∧
    actionRef traceOracle (host s) "a.b" =
      follow traceOracle (host s) .undef (.str "item") (followParts "a.b") :=
  ⟨_, rfl, each_action traceOracle bindA outer _ (js "a") none (.str "item") 0 rfl _ rfl "a.b" "a" _
    (by simp [show SvelteStatic.firstSegment "a.b" = "a" by decide])⟩

/-- A snippet parameter is the action (use.name.scope). -/
example : ∃ s, snippetScope bindA outer ⟨some (js "a"), [], []⟩ [.str "arg"] = .ok s ∧
    actionRef traceOracle (host s) "a" =
      follow traceOracle (host s) .undef (.str "arg") (followParts "a") :=
  ⟨_, rfl, snippet_action traceOracle bindA outer _ ⟨some (js "a"), [], []⟩ (js "a") rfl _ rfl _ rfl
    "a" "a" _ (by simp [show SvelteStatic.firstSegment "a" = "a" by decide])⟩

/-- A const tag is the action (use.name.scope). -/
example : ∃ s, fragScope bindA outer [.constTag (js "a") (js "v")] = .ok s ∧
    actionRef traceOracle (host s) "a" =
      follow traceOracle (host s) .undef (.str "const") (followParts "a") := by
  refine ⟨_, rfl, ?_⟩
  exact action_innermost traceOracle [] outer [("a", .str "const")] "a" "a" _ rfl
    (by simp [show SvelteStatic.firstSegment "a" = "a" by decide])

/-- The parts of a name (sec-use-directive-static-semantics): the separators are `.` and `?.`, and
    an empty part ends the reference. -/
example : followParts "a?.b.c-d" = [(true, "b"), (false, "c-d")] ∧ followParts "a..b" = [] ∧
    SvelteStatic.firstSegment "a?.b" = "a" := by decide

end SvelteRender.Pkg14ElementDirectives01.Examples
