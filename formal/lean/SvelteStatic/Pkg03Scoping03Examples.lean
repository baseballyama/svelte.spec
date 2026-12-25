/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: programs that satisfy the hypotheses of the
  theorems of the package, with the result of `checkModule` or `checkComponent`
  (sec-assignments-early-errors). The spans identify the nodes; those of the template are not the
  positions of a source text.
-/
import SvelteStatic.Pkg03Scoping03Component

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

section Examples

/-- `Denotes` as a test of the references of a program. -/
theorem denotes_of {p : Prog} {s b : Span}
    (h : p.sites.any (fun r => decide (r.sp = s) &&
      decide ((p.resolve r).map (·.sp) = some b)) = true) : Denotes p s b := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.map_eq_some_iff] at h
  obtain ⟨h1, d, h2, h3⟩ := h
  exact ⟨r, hr, h1, d, h2, h3⟩

/-- A global reference as a test of the references of a program. -/
theorem not_denotes_of {p : Prog} {s : Span}
    (h : p.sites.all (fun r => !decide (r.sp = s) || (p.resolve r).isNone) = true) :
    ¬ ∃ b, Denotes p s b := by
  rintro ⟨b, r, hr, rfl, d, h2, _⟩
  have := List.all_eq_true.mp h r hr
  simp [h2] at this

/-- An identifier of one character. -/
def exI (n : String) (a : Nat) : Es := .ident n ⟨a, a + 1⟩
/-- The literal 1. -/
def exOne (a : Nat) : Es := .lit (.number "1") ⟨a, a + 1⟩
/-- An expression statement. -/
def exStmt (e : Es) (a b : Nat) : Es := .node "ExpressionStatement" [e] ⟨a, b⟩
/-- The assignment `t = 1` at `[a, b)`. -/
def exSet (t : Es) (a b : Nat) : Es := .assign "=" t (exOne (b - 1)) ⟨a, b⟩

/-! ### A Svelte module -/

/-- `const c = 1;` -/
def exConst : Es := .varDecl .const_ [.declarator (exI "c" 6) [exOne 10] ⟨6, 11⟩] ⟨0, 12⟩
/-- `import { i } from "x";` -/
def exImport : Es := .importDecl "x" [(⟨"i", ⟨22, 23⟩⟩, false)] ["i"] ⟨13, 35⟩
/-- `[c, ...i] = 1;`, where `i` is inside a rest element. -/
def exPattern : Es := .arrayPat [exI "c" 41, .rest (exI "i" 47) ⟨44, 48⟩] ⟨40, 49⟩
/-- `i! = 1;` -/
def exWrapped : Es := .node "TSNonNullExpression" [exI "i" 60] ⟨60, 62⟩
/-- `let v = 1;` -/
def exLet : Es := .varDecl .let_ [.declarator (exI "v" 74) [exOne 78] ⟨74, 79⟩] ⟨70, 80⟩
/-- `for (c of 1) ;` -/
def exFor : Es := .forInOf false (exI "c" 95) (exOne 100) (.node "EmptyStatement" [] ⟨104, 105⟩) ⟨90, 105⟩
/-- `c.x`. -/
def exMember : Es := .member (exI "c" 120) [] (.name "x") ⟨120, 123⟩

/-- `[v, g] = 1;`, a variable and a global reference. -/
def exFree : Es := .arrayPat [exI "v" 141, exI "g" 144] ⟨140, 146⟩

/-- The module of the examples. -/
def exModule : List Es := [exConst, exImport, exStmt (exSet exPattern 40 53) 40 54,
  exStmt (exSet exWrapped 60 66) 60 67, exLet, exFor, exStmt (exSet exMember 120 127) 120 128,
  exStmt (exSet exFree 140 150) 140 151]

/-- The fragment of a statement of a Svelte module. -/
def exFrag (e : Es) : Frag :=
  ⟨e, .stmt, .svelteModule, { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩

/-- The constant in the pattern and the import in the wrapper are rejected; the import in the rest
    element, the constant in the head of the `for` statement, the member and the variables are
    accepted (scope.assign.const, scope.assign.import, scope.assign.patterns,
    scope.assign.allowed). -/
theorem ex_module : checkModule exModule = .ok [⟨.base .constant_assignment, ⟨41, 42⟩⟩,
    ⟨.base .constant_assignment, ⟨60, 61⟩⟩] := by rfl

theorem ex_assigns_pattern : Assigns (moduleProg exModule) .expr exPattern :=
  ⟨exFrag exModule[2], _, _, ⟨.tail _ (.tail _ (.head _)), .kid (.head _) (.refl _ _)⟩,
    .inl ⟨_, _, _, rfl⟩⟩
theorem ex_assigns_wrapped : Assigns (moduleProg exModule) .expr exWrapped :=
  ⟨exFrag exModule[3], _, _, ⟨.tail _ (.tail _ (.tail _ (.head _))), .kid (.head _) (.refl _ _)⟩,
    .inl ⟨_, _, _, rfl⟩⟩
theorem ex_assigns_free : Assigns (moduleProg exModule) .expr exFree :=
  ⟨exFrag exModule[7], _, _, ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))), .kid (.head _) (.refl _ _)⟩, .inl ⟨_, _, _, rfl⟩⟩
theorem ex_assigns_member : Assigns (moduleProg exModule) .expr exMember :=
  ⟨exFrag exModule[6], _, _, ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    .kid (.head _) (.refl _ _)⟩, .inl ⟨_, _, _, rfl⟩⟩
theorem ex_assigns_for : Assigns (moduleProg exModule) .head (exI "c" 95) :=
  ⟨exFrag exModule[5], _, _, _, _, _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    .refl _ _⟩

/-- `AssignedName` outside and inside a rest element. -/
theorem ex_name_element : AssignedName "c" ⟨41, 42⟩ false exPattern := .element (.head _) .ident
theorem ex_name_rest : AssignedName "i" ⟨47, 48⟩ true exPattern :=
  .element (.tail _ (.head _)) (.rest .ident)
theorem ex_name_wrapped : AssignedName "i" ⟨60, 61⟩ false exWrapped :=
  .wrapper (by decide) .ident

/-- The hypotheses of `module_constant` for a `const` declaration and for an import. -/
example : ⟨.base .constant_assignment, ⟨41, 42⟩⟩ ∈ [(⟨.base .constant_assignment, ⟨41, 42⟩⟩ : UDiag),
    ⟨.base .constant_assignment, ⟨60, 61⟩⟩] :=
  module_constant (m := "c") (b := ⟨6, 7⟩) ex_module ex_assigns_pattern ex_name_element
    (denotes_of (by rfl)) (.inl ⟨exFrag exConst, _, _, _, _, _, _, _, rfl,
      ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩)
example : ⟨.base .constant_assignment, ⟨60, 61⟩⟩ ∈ [(⟨.base .constant_assignment, ⟨41, 42⟩⟩ : UDiag),
    ⟨.base .constant_assignment, ⟨60, 61⟩⟩] :=
  module_constant (m := "i") (b := ⟨22, 23⟩) ex_module ex_assigns_wrapped ex_name_wrapped
    (denotes_of (by rfl)) (.inr ⟨exFrag exImport, _, _, _, _, _,
      ⟨.tail _ (.head _), .refl _ _⟩, .head _⟩)

/-- `DeclAt` for the constant, the import and the variable of the module. -/
theorem ex_decl_const : DeclAt (moduleProg exModule).erase .constant "c" ⟨6, 7⟩ :=
  .constVar (f := exFrag exConst) ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩
theorem ex_decl_import : DeclAt (moduleProg exModule).erase .constant "i" ⟨22, 23⟩ :=
  .import_ (f := exFrag exImport) ⟨.tail _ (.head _), .refl _ _⟩ (.head _)
theorem ex_decl_let : DeclAt (moduleProg exModule).erase .free "v" ⟨74, 75⟩ :=
  .otherVar (f := exFrag exLet) (k := .let_) (i := [exOne 78])
    ⟨_, _, _, _, _, rfl, ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))), .kid (.head _) (.refl _ _)⟩, .head _⟩
    (by decide) (by rintro ⟨_, _, _, _, _, h, _⟩; cases h)

/-- `constant_exempt` for a rest element and for the head of a `for` statement
    (scope.assign.patterns). -/
example (c : UCode) : ⟨c, ⟨47, 48⟩⟩ ∉
    diagsOf true (moduleProg exModule).erase ⟨.expr, erase exPattern⟩ :=
  constant_exempt ex_module ex_assigns_pattern ex_name_rest
    (.inr (fun h => absurd (mem_checkedNames_iff.mpr h) (by decide))) (denotes_of (by rfl))
    ex_decl_import c
example (c : UCode) : ⟨c, ⟨95, 96⟩⟩ ∉
    diagsOf true (moduleProg exModule).erase ⟨.head, erase (exI "c" 95)⟩ :=
  constant_exempt ex_module ex_assigns_for .ident (.inl rfl) (denotes_of (by rfl)) ex_decl_const c

/-- `assign_allowed` for a variable and a global reference, and `assign_member`
    (scope.assign.allowed). -/
example : diagsOf true (moduleProg exModule).erase ⟨.expr, erase exFree⟩ = [] :=
  assign_allowed ex_module ex_assigns_free (fun n s w hn => by
    have h : (n, s) ∈ [("v", (⟨141, 142⟩ : Span)), ("g", ⟨144, 145⟩)] :=
      mem_assignedNames_iff.mpr ⟨w, hn⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, denotes_of (by rfl), ex_decl_let⟩
    · exact .inl (not_denotes_of (by rfl)))
example : diagsOf true (moduleProg exModule).erase ⟨.expr, erase exMember⟩ = [] :=
  assign_member ex_module ex_assigns_member rfl

/-- `all_allowed`: the module with `let v = 1; [v, g] = 1;` has no diagnostic. -/
theorem ex_allowed : checkModule [exLet, exStmt (exSet exFree 140 150) 140 151] = .ok [] := by rfl
example : ∀ k t n s, Assigns (moduleProg [exLet, exStmt (exSet exFree 140 150) 140 151]).erase k t →
    (n, s) ∈ assignedNames t →
    Allowed (moduleProg [exLet, exStmt (exSet exFree 140 150) 140 151]).erase s := by
  intro k t n s ha hn
  have h : (n, s) ∈ (assignments (moduleProg [exLet, exStmt (exSet exFree 140 150) 140 151]).erase).flatMap
      (fun a => assignedNames a.target) := List.mem_flatMap.mpr ⟨⟨k, t⟩, mem_assignments.mpr ha, hn⟩
  have h : (n, s) ∈ [("v", (⟨141, 142⟩ : Span)), ("g", ⟨144, 145⟩)] := h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨⟨74, 75⟩, "v", denotes_of (by rfl), .otherVar (f := exFrag exLet) (k := .let_)
      (i := [exOne 78]) ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩
      (by decide) (by rintro ⟨_, _, _, _, _, h, _⟩; cases h)⟩
  · exact .inl (not_denotes_of (by rfl))

/-! ### A component -/

/-- A JavaScript fragment of the component. -/
def exJs (k : JsKind) (a : Nat) : Js := ⟨k, ⟨a, a + 1⟩, ""⟩

/-- `$props.id()`. -/
def exPropsId : Es :=
  .call (.member (.ident "$props" ⟨48, 54⟩) [] (.name "id") ⟨48, 57⟩) [] false ⟨48, 59⟩
/-- `let p = $props.id();` -/
def exIdDecl : Es := .varDecl .let_ [.declarator (exI "p" 44) [exPropsId] ⟨44, 59⟩] ⟨40, 60⟩

/-- The trees of the JavaScript fragments of the component, by their position. -/
def exTree (j : Js) : List Es :=
  match j.span.start with
  | 0 => [exConst, exImport, exIdDecl]
  | 100 => [exOne 100]
  | 110 => [exI "e" 110]
  | 120 => [exSet (.arrayPat [exI "e" 121, exI "n" 123] ⟨120, 125⟩) 120 130]
  | 131 => [exI "e" 131]
  | 150 => [exI "q" 150]
  | 160 => [exSet (exI "q" 160) 160 165]
  | 170 => [exI "k" 170]
  | 172 => [exOne 172]
  | 180 => [exOne 180]
  | 182 => [exI "v" 182]
  | 190 => [exI "x" 190]
  | 210 => [exI "m" 210]
  | 220 => [exSet (exI "l" 220) 220 225]
  | 230 => [.assign "=" (exI "p" 230) (exSet (exI "k" 234) 234 239) ⟨230, 239⟩]
  | 240 => [exI "c" 240]
  | _ => []

/-- `{#each 1 as e, n}{[e, n] = 1}<input bind:value={e} />{/each}` -/
def exEach : EachBlock :=
  ⟨exJs .expression 100, some (exJs .pattern 110), some ⟨"n", ⟨112, 113⟩⟩, none,
    [.expressionTag ⟨exJs .expression 120, ⟨119, 131⟩⟩,
      .element ⟨.regular, "input", ⟨133, 134⟩, [.directive ⟨.bind, "value", [],
        some (.expression (exJs .expression 131) false ⟨131, 132⟩), ⟨135, 136⟩, ⟨135, 137⟩⟩], [],
        .selfClosing, ⟨132, 138⟩⟩], none, ⟨90, 140⟩⟩
/-- `{#snippet s(q)}{q = 1}{/snippet}` -/
def exSnippet : SnippetBlock :=
  ⟨⟨"s", ⟨147, 148⟩⟩, none, exJs .pattern 150, [.expressionTag ⟨exJs .expression 160, ⟨159, 166⟩⟩],
    ⟨145, 168⟩⟩
/-- `{@const k = 1}` -/
def exConstTag : ConstTag := ⟨exJs .pattern 170, exJs .expression 172, ⟨169, 174⟩⟩
/-- The clauses of `{#await 1 then v}{:catch x}{/await}`. -/
def exThen : AwaitClause := ⟨some (exJs .pattern 182), [], true, ⟨181, 185⟩⟩
def exCatch : AwaitClause := ⟨some (exJs .pattern 190), [], false, ⟨189, 192⟩⟩
def exAwait : AwaitBlock := ⟨exJs .expression 180, none, some exThen, some exCatch, ⟨178, 195⟩⟩
/-- `let:l` and `let:y={m}`. -/
def exLetName : Directive := ⟨.let_, "l", [], none, ⟨200, 201⟩, ⟨198, 201⟩⟩
def exLetValue : Directive := ⟨.let_, "y", [],
  some (.expression (exJs .pattern 210) false ⟨210, 211⟩), ⟨205, 206⟩, ⟨203, 212⟩⟩
/-- `<Foo let:l let:y={m}>{l = 1}</Foo>` -/
def exFoo : Element := ⟨.component, "Foo", ⟨196, 197⟩, [.directive exLetName, .directive exLetValue],
  [.expressionTag ⟨exJs .expression 220, ⟨219, 226⟩⟩], .selfClosing, ⟨196, 228⟩⟩
/-- `bind:this={c}` -/
def exBindThis : Directive := ⟨.bind, "this", [],
  some (.expression (exJs .expression 240) false ⟨240, 241⟩), ⟨242, 243⟩, ⟨242, 244⟩⟩
/-- `<div bind:this={c}></div>` -/
def exDiv : Element := ⟨.regular, "div", ⟨245, 246⟩, [.directive exBindThis], [], .selfClosing,
  ⟨244, 249⟩⟩
/-- The script of the component. -/
def exScript : Script := ⟨⟨0, 60⟩, [], exJs .program 0, []⟩

/-- The component: `const c = 1; import { i } from "x"; let p = $props.id();`, the nodes above and
    `{p = k = 1}`. -/
def exComp : Component where
  source := ""
  ts := false
  scripts := [exScript]
  styles := []
  options := []
  fragment := [.eachBlock exEach, .snippetBlock exSnippet, .constTag exConstTag, .awaitBlock exAwait,
    .element exFoo, .expressionTag ⟨exJs .expression 230, ⟨229, 240⟩⟩, .element exDiv]

/-- The input of the check with the compile option `runes`. -/
def exInput (runes : Bool) : UInput where
  «syntax» := ⟨[], []⟩
  «static» := { bound := [], sites := [] }
  codes := {}
  compileOptions := .object [⟨"runes", .bool runes⟩]

theorem ex_mode (r : Bool) : ((exInput r).ctx exComp).runes = r := by cases r <;> rfl

/-- The result in runes mode. -/
def exDiags : List UDiag := [⟨.base .each_item_invalid_assignment, ⟨121, 122⟩⟩,
  ⟨.base .constant_assignment, ⟨123, 124⟩⟩, ⟨.base .snippet_parameter_assignment, ⟨160, 161⟩⟩,
  ⟨.base .constant_assignment, ⟨220, 221⟩⟩, ⟨.base .constant_assignment, ⟨230, 231⟩⟩,
  ⟨.base .constant_assignment, ⟨234, 235⟩⟩, ⟨.base .each_item_invalid_assignment, ⟨131, 132⟩⟩,
  ⟨.base .constant_binding, ⟨240, 241⟩⟩]
/-- The result in legacy mode: without the errors of the each item and of `$props.id()`. -/
def exDiagsLegacy : List UDiag := [⟨.base .constant_assignment, ⟨123, 124⟩⟩,
  ⟨.base .snippet_parameter_assignment, ⟨160, 161⟩⟩, ⟨.base .constant_assignment, ⟨220, 221⟩⟩,
  ⟨.base .constant_assignment, ⟨234, 235⟩⟩, ⟨.base .constant_binding, ⟨240, 241⟩⟩]

theorem ex_component : checkComponent (exInput true) exTree exComp = .ok exDiags := by rfl
theorem ex_component_legacy :
    checkComponent (exInput false) exTree exComp = .ok exDiagsLegacy := by rfl

/-- Every form of template declaration of the component (`TemplateDecl`). -/
theorem ex_decls : TemplateDecl exTree exComp.fragment .constant "k" ⟨170, 171⟩ ∧
    TemplateDecl exTree exComp.fragment .constant "n" ⟨112, 113⟩ ∧
    TemplateDecl exTree exComp.fragment .constant "v" ⟨182, 183⟩ ∧
    TemplateDecl exTree exComp.fragment .constant "x" ⟨190, 191⟩ ∧
    TemplateDecl exTree exComp.fragment .constant "l" ⟨200, 201⟩ ∧
    TemplateDecl exTree exComp.fragment .constant "m" ⟨210, 211⟩ ∧
    TemplateDecl exTree exComp.fragment .eachItem "e" ⟨110, 111⟩ ∧
    TemplateDecl exTree exComp.fragment .snippetParam "q" ⟨150, 151⟩ ∧
    TemplateDecl exTree exComp.fragment .free "s" ⟨147, 148⟩ := by
  have he : NodeIn exComp.fragment (.eachBlock exEach) := .here (.head _)
  have hs : NodeIn exComp.fragment (.snippetBlock exSnippet) := .here (.tail _ (.head _))
  have hc : NodeIn exComp.fragment (.constTag exConstTag) := .here (.tail _ (.tail _ (.head _)))
  have ha : NodeIn exComp.fragment (.awaitBlock exAwait) :=
    .here (.tail _ (.tail _ (.tail _ (.head _))))
  have hf : NodeIn exComp.fragment (.element exFoo) :=
    .here (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact ⟨.constTag hc (.head _) (.head _), .eachIndex (i := ⟨"n", ⟨112, 113⟩⟩) he rfl,
    .thenValue ha rfl rfl (.head _) (.head _), .catchError ha rfl rfl (.head _) (.head _),
    .letName (d := exLetName) hf (.head _) rfl rfl,
    .letValue (d := exLetValue) hf (.tail _ (.head _)) rfl rfl rfl (.head _) (.head _),
    .eachItem he rfl (.head _) (.head _), .snippetParam hs (.head _) (.head _), .snippetName hs⟩

/-- An assignment of an expression tag of the component. -/
theorem ex_tag_assigns {ch : List ScopeId} {t : Es} {j : Js} {x v : Es} {sp : Span} {o : Option Bool}
    (h : ⟨x, .expr, .template, ctxOf templateTop ch⟩ ∈ (assignProg exTree o exComp).frags)
    (_ : exTree j = [x]) (hx : x = .assign "=" t v sp) : Assigns (assignProg exTree o exComp) .expr t :=
  ⟨_, x, _, ⟨h, .refl _ _⟩, .inl ⟨_, _, _, hx⟩⟩

/-- The scope chain of the root fragment. -/
def exRoot : List ScopeId := [templateScope, instanceScope, moduleScope]

/-- `component_constant` for the binding of a `let:` directive (scope.assign.const). -/
example : ⟨.base .constant_assignment, ⟨220, 221⟩⟩ ∈ exDiags :=
  component_constant (b := ⟨200, 201⟩) (m := "l") ex_component
    (ex_tag_assigns (j := exJs .expression 220)
      (ch := scopeAt 196 2 :: scopeAt 196 1 :: exRoot)
      (List.mem_of_getElem? (i := 18) rfl) rfl rfl) .ident
    (denotes_of (by rfl)) (.template ex_decls.2.2.2.2.1)

/-- `component_eachItem`, `component_eachItem_legacy` and `component_snippetParam`
    (scope.assign.each-item, scope.assign.snippet-param). -/
theorem ex_each_assigns (o : Option Bool) : Assigns (assignProg exTree o exComp) .expr
    (.arrayPat [exI "e" 121, exI "n" 123] ⟨120, 125⟩) :=
  ex_tag_assigns (j := exJs .expression 120) (ch := scopeAt 90 2 :: scopeAt 90 1 :: exRoot)
    (List.mem_of_getElem? (i := 6) rfl) rfl rfl
example : ⟨.base .each_item_invalid_assignment, ⟨121, 122⟩⟩ ∈ exDiags :=
  component_eachItem (b := ⟨110, 111⟩) (m := "e") ex_component (ex_mode true) (ex_each_assigns _)
    (.element (.head _) .ident) (denotes_of (by rfl)) ex_decls.2.2.2.2.2.2.1
example (c : UCode) := component_eachItem_legacy (b := ⟨110, 111⟩) (m := "e") ex_component_legacy
  (ex_mode false) (ex_each_assigns _) (.element (.head _) .ident) (denotes_of (by rfl))
  ex_decls.2.2.2.2.2.2.1 c
example : ⟨.base .snippet_parameter_assignment, ⟨160, 161⟩⟩ ∈ exDiagsLegacy :=
  component_snippetParam (b := ⟨150, 151⟩) (m := "q") ex_component_legacy
    (ex_tag_assigns (j := exJs .expression 160) (ch := scopeAt 145 2 :: scopeAt 145 1 :: exRoot)
      (List.mem_of_getElem? (i := 10) rfl) rfl rfl) .ident
    (denotes_of (by rfl)) ex_decls.2.2.2.2.2.2.2.1

/-- `component_propsId` for `let p = $props.id()` (scope.assign.props-id). -/
example : ⟨.base .constant_assignment, ⟨230, 231⟩⟩ ∈ exDiags :=
  component_propsId (b := ⟨44, 45⟩) (m := "p") (kd := .let_) ex_component (ex_mode true)
    (ex_tag_assigns (j := exJs .expression 230) (ch := exRoot)
      (List.mem_of_getElem? (i := 19) rfl) rfl rfl) .ident
    (denotes_of (by rfl))
    (f := ⟨exIdDecl, .stmt, .instanceScript, ctxOf instanceTop [instanceScope, moduleScope]⟩)
    ⟨_, _, _, _, _, rfl, ⟨.tail _ (.tail _ (.head _)), .kid (.head _) (.refl _ _)⟩, .head _⟩
    (by decide) ⟨_, _, _, _, _, rfl, by rfl⟩

/-- `component_bind_constant` for `bind:this={c}` and a `const` declaration of the script
    (scope.assign.binding-const). -/
example : ⟨.base .constant_binding, ⟨240, 241⟩⟩ ∈ exDiags :=
  component_bind_constant (b := ⟨6, 7⟩) (n := "c") (m := "c") ex_component
    (.here (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (e := exDiv) (d := exBindThis) (.head _) rfl (.inr ⟨_, _, rfl, rfl, .head _⟩) rfl
    (denotes_of (by rfl)) (.script (s := exScript) (.inr rfl) (.head _) (.head _) (.head _))

/-- A declaration tag (`Constant.declTag`): `{const d = 1}`. -/
example : Constant (fun _ => [exConst]) [.declarationTag ⟨exJs .program 0, ⟨0, 1⟩⟩]
    (assignProg (fun _ => [exConst]) none { exComp with
      scripts := [], fragment := [.declarationTag ⟨exJs .program 0, ⟨0, 1⟩⟩] }) "c" ⟨6, 7⟩ :=
  Constant.declTag (c := { exComp with
    scripts := [], fragment := [.declarationTag ⟨exJs .program 0, ⟨0, 1⟩⟩] })
    (.here (.head _)) (.head _) (.head _) (.head _)

/-! ### The scopes of `let:` directives -/

/-- `<Foo let:l><p slot="s" let:m title={l}></p></Foo>`: the start tag of the element for the named
    slot is in the scope of its own directive, and not in that of the component's
    (sec-let-directive-scoping). -/
example : (nodesScoped exTree exRoot exRoot [.element { exFoo with children := [.element ⟨.regular, "p",
      ⟨221, 222⟩, [.attribute { (default : Attribute) with name := "slot", value := .chunks default [.text "s" "s" ⟨0, 0⟩] },
        .spread (exJs .expression 131) ⟨0, 0⟩], [], .selfClosing, ⟨220, 224⟩⟩] }]).map
      (fun f => (f.root.span, f.ctx.chain)) =
    [(⟨200, 201⟩, scopeAt 196 1 :: exRoot), (⟨210, 211⟩, scopeAt 196 1 :: exRoot),
      (⟨131, 132⟩, scopeAt 220 1 :: scopeAt 196 2 :: exRoot)] := by rfl

end Examples

end SvelteStatic.Pkg03Scoping03
