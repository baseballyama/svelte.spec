/-
  Annex D.5 (SvelteStatic), package 06-props-07: programs that satisfy the hypotheses of the theorems of the package, with the result of each check (props.rest.reassign). The programs are
  those of `let { a, ...r } = $props(); r = 1;`, in the instance script, with `{r}` in the template.
-/
import SvelteStatic.Pkg06Props07
import SvelteStatic.Pkg06Props03Examples
import SvelteStatic.Pkg03Scoping03Examples

namespace SvelteStatic.Pkg06Props07.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding isFunc
open SvelteStatic.Pkg06Props03 (IsRuneInit PropsDecl BindsAs KeyEntry exOpts exScript exFrag exLet exCall check_eq ex_propsInit)

/-- `{ a, ...r }`. -/
def pat : Es := .objectPat [.property [] (.ident "a" ⟨6, 7⟩) ⟨6, 7⟩, .rest (.ident "r" ⟨12, 13⟩) ⟨9, 13⟩] ⟨4, 15⟩
/-- `$props()`. -/
def call : Es := exCall "$props" [] 18 26
def decl : Es := exLet pat call 0 27
/-- `r = 1;` -/
def asg : Es := .assign "=" (.ident "r" ⟨28, 29⟩) (.lit (.number "1") ⟨32, 33⟩) ⟨28, 33⟩
def stmt : Es := .node "ExpressionStatement" [asg] ⟨28, 34⟩
def prog : Prog := exScript [decl, stmt]

theorem denotes : Denotes prog ⟨28, 29⟩ ⟨12, 13⟩ := Pkg06Props03.denotes_of (by decide +kernel) (by decide +kernel)

/-- `reassign_allowed`: the assignment has no diagnostic. -/
theorem checked : Pkg03Scoping03.checkAssign true prog = .ok [] := by rfl
theorem assigns : Pkg03Scoping03.Assigns prog .expr (.ident "r" ⟨28, 29⟩) :=
  ⟨exFrag stmt, _, _, ⟨.tail _ (.head _), .kid (.head _) (.refl _ _)⟩, .inl ⟨_, _, _, rfl⟩⟩
example : Pkg03Scoping03.diagsOf true prog.erase ⟨.expr, erase (.ident "r" ⟨28, 29⟩)⟩ = [] :=
  reassign_allowed checked assigns fun n s w hn => by
    cases hn with
    | ident =>
      exact ⟨⟨12, 13⟩, exFrag decl, "r", .let_, _, _, Pkg03Scoping03.denotes_of (by rfl), ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .tail _ (.head _)⟩, by decide, ⟨⟨18, 24⟩, _, _, _, rfl, by rfl⟩⟩

/-- `reassign_no_local_warning`: `r = 1` at the top level of the script, where the read `[r]` in its place warns. -/
def keys : List KeyEntry := [⟨⟨6, 7⟩, .name "a"⟩]
theorem no_warning : Pkg06Props03.check (exOpts false) keys prog = .ok [] := check_eq (by decide +kernel) (by decide +kernel)
theorem read_warns : Pkg06Props03.check (exOpts false) keys (exScript [decl, .node "ExpressionStatement" [.ident "r" ⟨28, 29⟩] ⟨28, 34⟩]) =
    .ok [⟨.es .state_referenced_locally, ⟨28, 29⟩⟩] := check_eq (by decide +kernel) (by decide +kernel)
theorem declared : PropsDecl prog (exFrag decl) .let_ pat [] :=
  ⟨_, ⟨rfl, _, _, _, ⟨.head _, .refl _ _⟩, .head _⟩, ex_propsInit (by decide +kernel)⟩
example : ⟨.es .state_referenced_locally, ⟨28, 29⟩⟩ ∉ ([] : List UDiag) :=
  reassign_no_local_warning (n := "r") (f := exFrag stmt) (anc := [asg, stmt]) (vk := .rest) no_warning ⟨.tail _ (.head _), .kid (.head _) (.kid (.head _) (.refl _ _))⟩ trivial
    (by simp [BindPos, asg]) declared ⟨_, _, "r", _, rfl, .tail _ (.head _)⟩ denotes
    ⟨exFrag stmt, asg, _, "r", ⟨.tail _ (.head _), .kid (.head _) (.refl _ _)⟩, .inl ⟨_, _, _, rfl⟩⟩

/-- `reassign_no_update_warning`: the variable is reassigned and `{r}` reads it, and with the initializer `f()` there is a warning. -/
def source (i : Es) : Pkg04State03.Source where
  scripts := [exFrag (exLet pat i 0 27), exFrag stmt]
  template := [⟨⟨.ident "r" ⟨40, 41⟩, .expr, .template, ctxOf templateTop [templateScope, instanceScope, moduleScope]⟩, false, false⟩]
  runesOption := some true
theorem not_reported : Pkg04State03.check (source call) = .ok [] := by rfl
theorem reported : Pkg04State03.check (source (exCall "f" [] 18 21)) = .ok [⟨.base .non_reactive_update, ⟨12, 13⟩⟩] := by rfl
example : ⟨.base .non_reactive_update, ⟨12, 13⟩⟩ ∉ ([] : List UDiag) :=
  reassign_no_update_warning (m := "r") (k := .let_) not_reported
    ⟨_, .head _, rfl, .inr rfl, _, _, _, _, .head _, .tail _ (.head _), .inl rfl⟩ ⟨_, _, _, _, rfl, by rfl⟩

end SvelteStatic.Pkg06Props07.Examples
