/-
  Annex D.5 (SvelteStatic), package 06-props-07: an assignment to the rest binding or to the binding of the identifier form of a props declaration causes no compile error and no
  warning (props.rest.reassign; sec-props-rune-client, sec-assignments-early-errors, sec-state-warnings, sec-props-rune-warnings).

  * `props_not_id`, `reassign_allowed`: no error of sec-assignments-early-errors;
  * `reassign_no_update_warning`: no `non_reactive_update`, although the variable is not reactive;
  * `reassign_no_local_warning`: no `state_referenced_locally` at the assignment.

  Each theorem is about the check that has the rule: `checkAssign` (package 03-scoping-03), `check` of package 04-state-03, and `check` of package 06-props-03.
-/
import SvelteStatic.Pkg03Scoping03Thm
import SvelteStatic.Pkg04State03NonReactive
import SvelteStatic.Pkg06Props03Warn

namespace SvelteStatic.Pkg06Props07

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding isFunc
open SvelteStatic.Pkg06Props03 (IsRuneInit PropsDecl BindsAs BindKind KeyEntry)
open SvelteStatic.Pkg03Scoping03 (AssignKind)
open SvelteStatic.Pkg04State03 (TopVar Source PlainDecl NoRune IsPropsCall)

/-- An initializer that is a call `$props()` is not a call `$props.id()` (sec-props-id). -/
theorem props_not_id {p : Prog} {i : List Es} (h : IsRuneInit p "$props" i) : ¬ Pkg03Scoping03.IsPropsIdCall p i := by
  obtain ⟨_, _, _, _, rfl, _⟩ := h
  rintro ⟨_, _, _, _, _, h, _⟩
  cases h

/-- **An assignment to a variable of a props declaration is no error** (props.rest.reassign): an assignment of any form (a plain or compound assignment, an update expression, a destructuring pattern, the head of a `for` statement, a
  `bind:` directive), each of whose assigned names denotes a variable of a declarator with `let` or `var` whose initializer is a call `$props()`, so the rest binding or the binding of the identifier form, has no diagnostic. -/
theorem reassign_allowed {runes : Bool} {p : Prog} {k : AssignKind} {t : Es} {ds : List UDiag} (h : Pkg03Scoping03.checkAssign runes p = .ok ds) (ha : Pkg03Scoping03.Assigns p k t)
    (hall : ∀ n s w, Pkg03Scoping03.AssignedName n s w t →
      ∃ b f m vk i anc, Denotes p.erase s b ∧ DeclaredVar p.erase f m b vk i anc ∧ vk ≠ .const_ ∧ IsRuneInit p.erase "$props" i) :
    Pkg03Scoping03.diagsOf runes p.erase ⟨k, erase t⟩ = [] :=
  Pkg03Scoping03.assign_allowed h ha fun n s w hn => by
    obtain ⟨b, f, m, vk, i, anc, h1, h2, h3, h4⟩ := hall n s w hn
    exact .inr ⟨b, m, h1, .otherVar h2 h3 (props_not_id h4)⟩

/-- **No warning says that the variable is not reactive** (props.rest.reassign): for a variable of a declarator at the top level of the script whose initializer is a call `$props()`, `non_reactive_update` is not emitted, whatever assigns the
  variable and wherever the template reads it. -/
theorem reassign_no_update_warning {u : Source} {m : String} {b : Span} {k : VarKind} {i : List Es} {ds : List UDiag} (hok : Pkg04State03.check u = .ok ds) (hv : TopVar u m b k i) (hi : IsPropsCall u i) :
    ⟨.base .non_reactive_update, b⟩ ∉ ds := by
  rw [Pkg04State03.non_reactive_iff hok]
  rintro ⟨_, ⟨d, hd, hs, _, _, hn⟩, _⟩
  obtain ⟨d', hd', _, h1, _, h2, _⟩ := hv.decl
  have hw := Pkg04State03.Source.ok.prog (Pkg04State03.ok_of_check hok).1
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  have : d = d' := eq_of_nodup_map hw.1.1.2 hd hd' (hs.trans h1.symm)
  subst this
  rw [h2] at hn
  exact hn.2.2 hi

/-- **No warning at the assignment** (props.rest.reassign): the name of the rest binding, or of the binding of the identifier form, as the left operand of an assignment or the operand of an update expression does not cause
  `state_referenced_locally`, also at the top level of the script, where a read of the name does. -/
theorem reassign_no_local_warning {y : XCtx} {keys : List KeyEntry} {p : Prog} {f g : Frag} {n : String} {s b : Span} {k : VarKind} {t : Es} {rest anc : List Es} {ds : List UDiag} {vk : BindKind}
    (hok : Pkg06Props03.check y keys p = .ok ds) (h : Occ p f (.ident n s) anc) (hn : NotSpec anc) (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc) (hv : PropsDecl p g k t rest)
    (ht : BindsAs p t b vk) (hd : Denotes p s b) (hw : Written p s) : ⟨.es .state_referenced_locally, s⟩ ∉ ds :=
  fun h' => ((Pkg06Props03.props_referenced_locally_iff hok h hn hb hv ht hd).mp h').2.1 hw

end SvelteStatic.Pkg06Props07
