/-
  Annex D.5 (SvelteStatic): the first layer over `check` and `checkAll` of the subcommands `check`,
  `check-codes`, `check-es` and `check-ext` of `svelte-model` (sec-annex-d-core-executable,
  sec-annex-d-static-executable); the subcommands are in `LateCommand.lean`.

  `checkScoped` and `checkAllScoped` are `check` and `checkAll` with the diagnostics that depend on what an assigned name denotes
  (`ScopeCode`) computed in the scopes of sec-let-directive-scoping (`assignDiags` and `bindDiags`
  of Pkg91AnnexBLegacy01Scope.lean). `mem_checkScoped` and `checkScoped_other` relate `checkScoped`
  with `checkLets` and `check`, and `checkAllScoped_other` relates `checkAllScoped` with `checkAll`:
  every other code is reported exactly when they report it.
-/
import SvelteStatic.CodesCommand
import SvelteStatic.EsCodesCommand
import SvelteStatic.Pkg91AnnexBLegacy01Scope

namespace SvelteStatic

open SvelteCore Pkg91AnnexBLegacy01

/-- The diagnostics of assignments and `bind:` expressions that depend on what the assigned name
    denotes (`ScopeCode`), in the scopes of sec-let-directive-scoping. -/
def scopeDiags (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    List Diagnostic :=
  (bindDiags (mkCtx syn st o c) ++ assignDiags (mkCtx syn st o c)).filter (ScopeCode ·.code)

/-- `check` with `scopeDiags` for the codes `ScopeCode` (sec-let-directive-scoping). -/
def checkScoped (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    List Diagnostic :=
  (check syn st o c).filter (fun d => !ScopeCode d.code) ++ scopeDiags syn st o c

/-- `ScopeCode` for the codes of the extended model. -/
def xScopeCode : AnyCode → Bool
  | .base c => ScopeCode c
  | .ext _ => false

/-- `checkAll` with `scopeDiags` for the codes `ScopeCode` (sec-let-directive-scoping). They are
    compile errors, and a custom renderer component is not exempt from them. -/
def checkAllScoped (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) : List XDiagnostic :=
  (checkAll syn st jc co filtered c).filter (fun d => !xScopeCode d.code) ++
    (scopeDiags syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **For the codes that depend on the scope of an assigned name, `checkScoped` is `checkLets`.** -/
theorem mem_checkScoped {D : Diagnostic} (hs : ScopeCode D.code = true) :
    D ∈ checkScoped syn st o c ↔ D ∈ checkLets syn st o c := by
  simp [checkScoped, scopeDiags, checkLets, hs]

/-- **Every other code is reported by `checkScoped` exactly when `check` reports it.** -/
theorem checkScoped_other {D : Diagnostic} (hs : ScopeCode D.code = false) :
    D ∈ checkScoped syn st o c ↔ D ∈ check syn st o c := by
  simp [checkScoped, scopeDiags, hs]

/-- **Every other code is reported by `checkAllScoped` exactly when `checkAll` reports it.** -/
theorem checkAllScoped_other (jc : JsCodes) (co : OptValue) (filtered : List String)
    {D : XDiagnostic} (hs : xScopeCode D.code = false) :
    D ∈ checkAllScoped syn st jc co filtered c ↔ D ∈ checkAll syn st jc co filtered c := by
  simp only [checkAllScoped, List.mem_append, List.mem_filter, hs, Bool.not_false, and_true,
    or_iff_left_iff_imp]
  intro h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  have := (List.mem_filter.mp hd).2
  simp only [XDiagnostic.ofBase, xScopeCode] at hs
  rw [hs] at this; cases this

end

end SvelteStatic
