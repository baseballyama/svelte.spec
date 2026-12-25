/-
  Annex D.5 (SvelteStatic), package 03-scoping-02: two rules of sec-scoping for Svelte modules that
  neither `moduleDiags` (SvelteStatic/EsCodes.lean) nor `moduleRuneDiags`
  (SvelteStatic/ModRunes.lean) decides. `Unified.checkModuleU` runs `moduleScopeDiags`.

  * scope.duplicate in the function bodies of a module: two declarations of one scope with the same
    name, neither by `var` (`declaration_duplicate`);
  * scope.dollar.class-expression in a module: the name of a class expression that is a rune name
    and does not resolve gives the error of a reference to the rune at that position, which has no
    call around it (`modRuneDiags`: `rune_missing_parentheses`).

  The theorems are in Pkg03Scoping02Module.lean.
-/
import SvelteStatic.ModRunes

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore SvelteStatic.Es

/-- The declarations of a module that can be duplicates: not those of `var` declarations
    (scope.duplicate: "unless at least one of the two is declared by a `var` declaration") nor
    type-only imports, which ts.erase.imports removes. -/
def lexicalDecls (A : List Item) : List Decl :=
  (decls A).filter (fun d => d.form != .var_ && d.form != .typeImport)

/-- scope.duplicate in a module: the declarations whose name an earlier declaration of the same
    scope has. A duplicate at the top level of the module or in a block is already an early error
    of ECMA-262 (`js_parse_error`), so in a module that the parser accepts these are declarations of
    a function body. -/
def moduleDuplicates (A : List Item) : List Diagnostic :=
  (Ctx.laterDups (fun a b : Decl => a.name == b.name && decide (a.scope = b.scope)) []
    (lexicalDecls A)).map (fun d => diag .declaration_duplicate d.sp)

/-- scope.dollar.class-expression in a module, for the rune names: the errors that a reference with
    the name of the class expression has at its position (`modRuneDiags`, sec-runes-early-errors),
    when it does not resolve to a binding of the module. The name is not the object of a member
    access nor the callee of a call, so there are no steps. -/
def moduleClassRunes (A : List Item) : List Diagnostic :=
  A.flatMap fun
    | .classExpr n sp c =>
      let r : SiteRef := ⟨n, sp, c, [], .other⟩
      if isModRuneRef (decls A) r then modRuneDiags r else []
    | _ => []

/-- The two rules for a Svelte module (scope.duplicate, scope.dollar.class-expression). -/
def moduleScopeDiags (m : ModuleInput) : List Diagnostic :=
  moduleDuplicates (analyze m.roots) ++ moduleClassRunes (analyze m.roots)

end SvelteStatic.Pkg03Scoping02
