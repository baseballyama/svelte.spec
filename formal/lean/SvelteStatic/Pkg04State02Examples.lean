/-
  Annex D.5 (SvelteStatic), package 04-state-02: programs that satisfy the hypotheses of the theorems
  of the package, with the result of `check` or `checkTs` (sec-state-placement, sec-state-snapshot,
  sec-state-eager, sec-state-exports). The spans are those of the source texts in the comments.
-/
import SvelteStatic.Pkg04State02Exports
import SvelteStatic.Pkg04State02Free

namespace SvelteStatic.Pkg04State02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

section Examples

/-- An identifier. -/
def exI (n : String) (a b : Nat) : Es := .ident n ⟨a, b⟩
/-- The literal 1. -/
def exOne (a : Nat) : Es := .lit (.number "1") ⟨a, a + 1⟩
/-- An expression statement. -/
def exStmt (e : Es) (a b : Nat) : Es := .node "ExpressionStatement" [e] ⟨a, b⟩
/-- The call `$state(1)` at the position `a`. -/
def exState (a : Nat) : Es := .call (exI "$state" a (a + 6)) [exOne (a + 7)] false ⟨a, a + 9⟩
/-- The call `$state.snapshot(1)` at the position `a`. -/
def exSnapshot (a : Nat) : Es := .call (.member (exI "$state" a (a + 6)) [] (.name "snapshot")
  ⟨a, a + 15⟩) [exOne (a + 16)] false ⟨a, a + 18⟩
/-- The call `$state.eager(1)` at the position `a`. -/
def exEager (a : Nat) : Es := .call (.member (exI "$state" a (a + 6)) [] (.name "eager")
  ⟨a, a + 12⟩) [exOne (a + 13)] false ⟨a, a + 15⟩
/-- The fragment of a statement of a Svelte module. -/
def exFrag (e : Es) : Frag :=
  ⟨e, .stmt, .svelteModule, { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩

/-- `let { x } = $state(1); $state(1); let y = $state?.(1);` (state.placement.valid,
    state.placement.invalid, state.placement.optional-call). -/
def exPlace : List Es := [
  .varDecl .let_ [.declarator (.objectPat [.property [] (exI "x" 6 7) ⟨6, 7⟩] ⟨4, 9⟩) [exState 12]
    ⟨4, 21⟩] ⟨0, 22⟩,
  exStmt (exState 23) 23 33,
  .varDecl .let_ [.declarator (exI "y" 38 39) [.node "ChainExpression"
    [.call (exI "$state" 42 48) [exOne 51] true ⟨42, 53⟩] ⟨42, 53⟩] ⟨38, 53⟩] ⟨34, 54⟩]
theorem ex_place : checkTs (moduleProg exPlace) = .ok [⟨.base .state_invalid_placement, ⟨23, 29⟩⟩,
    ⟨.base .state_invalid_placement, ⟨42, 48⟩⟩] := by rfl

/-- `StateCall` and `ValidStatePlacement` for the first call (state.placement.valid). -/
example : ∃ anc, StateCall (moduleProg exPlace) (exFrag exPlace[0]) .state ⟨12, 18⟩ (exState 12)
    [exOne 19] false anc ∧ ValidStatePlacement (exState 12) anc :=
  ⟨_, ⟨⟨.head _, .kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))⟩, ⟨_, _, rfl, rfl⟩, rfl⟩,
    .head _⟩
/-- `StateCall` for the optional call (state.placement.optional-call). -/
example : ∃ call anc, StateCall (moduleProg exPlace) (exFrag exPlace[2]) .state ⟨42, 48⟩ call
    [exOne 51] true anc :=
  ⟨_, _, ⟨⟨.tail _ (.tail _ (.head _)),
    .kid (.head _) (.kid (.tail _ (.head _)) (.kid (.head _) (.refl _ _)))⟩, ⟨_, _, rfl, rfl⟩, rfl⟩⟩

/-- `this.x = $state(1)` in a constructor. -/
def exAssign (a : Nat) : Es := .assign "=" (.member (.leaf "ThisExpression" ⟨a, a + 4⟩) []
  (.name "x") ⟨a, a + 6⟩) (exState (a + 9)) ⟨a, a + 18⟩
/-- A class whose constructor has the body `s`. -/
def exClass (s : Es) : List Es := [.cls true [⟨"C", ⟨6, 7⟩⟩] [] [.method .constructor false
  (.name "constructor") [] (.func .expression [] [] [s] false ⟨21, 60⟩) ⟨10, 60⟩] ⟨0, 61⟩]
/-- `return this.x = $state(1);` is rejected, `this.x = $state(1);` is accepted
    (state.placement.constructor-return). -/
theorem ex_ctor_return : checkTs (moduleProg (exClass (.node "ReturnStatement" [exAssign 33]
    ⟨26, 52⟩))) = .ok [⟨.base .state_invalid_placement, ⟨42, 48⟩⟩] := by rfl
theorem ex_ctor : checkTs (moduleProg (exClass (exStmt (exAssign 26) 26 45))) = .ok [] := by rfl
/-- The hypotheses of `constructor_operand` and of `constructor_iff`. -/
example : ThisMemberTarget (.member (.leaf "ThisExpression" ⟨33, 37⟩) [] (.name "x") ⟨33, 39⟩) :=
  ⟨_, _, _, _, rfl, .inl ⟨_, rfl⟩⟩
example : ∃ f t asp y rest, StateCall (moduleProg (exClass (.node "ReturnStatement" [exAssign 33]
    ⟨26, 52⟩))) f .state ⟨42, 48⟩ (exState 42) [exOne 49] false
      (.assign "=" t (exState 42) asp :: y :: rest) ∧
    ∀ ks esp, y ≠ .node "ExpressionStatement" ks esp :=
  ⟨exFrag (exClass (.node "ReturnStatement" [exAssign 33] ⟨26, 52⟩))[0], _, _, _, _,
    ⟨⟨.head _, .kid (.head _) (.kid (.head _) (.kid (.head _) (.kid (.head _)
      (.kid (.tail _ (.head _)) (.refl _ _)))))⟩, ⟨_, _, rfl, rfl⟩, rfl⟩, by simp⟩

/-- `$state.snapshot(1); f(() => $state.eager(1));` (state.snapshot.anywhere,
    state.eager.anywhere). -/
def exAny : List Es := [exStmt (exSnapshot 0) 0 19,
  exStmt (.call (exI "f" 20 21) [.func .arrow [] [] [exEager 28] true ⟨22, 43⟩] false ⟨20, 44⟩)
    20 45]
theorem ex_any : checkTs (moduleProg exAny) = .ok [] := by rfl
example : ∃ anc, StateCall (moduleProg exAny) (exFrag exAny[1]) .stateEager ⟨28, 34⟩ (exEager 28)
    [exOne 41] false anc :=
  ⟨_, ⟨⟨.tail _ (.head _), .kid (.head _) (.kid (.tail _ (.head _)) (.kid (.head _) (.refl _ _)))⟩,
    ⟨_, _, rfl, ⟨_, rfl⟩⟩, rfl⟩⟩

/-- `let x = $state(1);` (18 code points) at the position `a`. -/
def exDecl (a : Nat) : Es := .varDecl .let_ [.declarator (exI "x" (a + 4) (a + 5))
  [exState (a + 8)] ⟨a + 4, a + 17⟩] ⟨a, a + 18⟩
/-- `export let x = $state(1);` -/
def exExport : Es := .node "ExportNamedDeclaration" [exDecl 7] ⟨0, 25⟩
/-- `function f() { x++; }` at the position 26. -/
def exUpdate : Es := .func .declaration [⟨"f", ⟨35, 36⟩⟩] []
  [exStmt (.update (exI "x" 41 42) ⟨41, 44⟩) 41 45] false ⟨26, 47⟩
/-- `x.y = 1;` at the position 26: not a reassignment of `x`. -/
def exMember : Es := exStmt (.assign "=" (.member (exI "x" 26 27) [] (.name "y") ⟨26, 29⟩)
  (exOne 32) ⟨26, 33⟩) 26 34
/-- `[...x] = 1;`: a rest element of an assignment pattern. -/
def exRest : Es := exStmt (.assign "=" (.arrayPat [.rest (exI "x" 30 31) ⟨27, 31⟩] ⟨26, 32⟩)
  (exOne 35) ⟨26, 36⟩) 26 37

/-- state.export.reassigned, state.export.not-reassigned. -/
theorem ex_export : checkTs (moduleProg [exExport, exUpdate]) =
    .ok [⟨.base .state_invalid_export, ⟨11, 12⟩⟩] := by rfl
theorem ex_export_rest : checkTs (moduleProg [exExport, exRest]) =
    .ok [⟨.base .state_invalid_export, ⟨11, 12⟩⟩] := by rfl
theorem ex_export_member : checkTs (moduleProg [exExport, exMember]) = .ok [] := by rfl

/-- `Exports`, `IsStateCall` and `Reassigned` for `export let x = $state(1)`. -/
example : Exports (moduleProg [exExport, exUpdate]) ⟨11, 12⟩ ⟨11, 12⟩ [exState 15] :=
  .declaration (f := exFrag exExport) (.head _) rfl rfl (.head _) (n := "x") (.head _)
example : IsStateCall (moduleProg [exExport, exUpdate]) [exState 15] :=
  ⟨.state, ⟨15, 21⟩, _, _, _, _, .inl rfl, rfl, rfl, rfl⟩
example : Reassigned (moduleProg [exExport, exUpdate]) ⟨11, 12⟩ :=
  ⟨"x", ⟨41, 42⟩, .inl ⟨exFrag exUpdate, _, _, _,
    ⟨.tail _ (.head _), .kid (.head _) (.kid (.head _) (.refl _ _))⟩, .head _, .inr ⟨_, rfl⟩⟩,
    (denotes_iff rfl).mpr ⟨_, rfl, rfl⟩⟩
example : ¬ Reassigned (moduleProg [exExport, exMember]) ⟨11, 12⟩ := by
  intro h
  have h1 := (invalid_export_iff (p := (moduleProg [exExport, exMember]).erase) ex_export_member
    (.declaration (f := exFrag exExport) (.head _) rfl rfl (.head _) (n := "x") (.head _))).mpr
    ⟨⟨.state, ⟨15, 21⟩, _, _, _, _, .inl rfl, rfl, rfl, rfl⟩, h⟩
  cases h1

/-- `let x = $state(1); export { x as y }; export default x; x = 1;`
    (state.export.reassigned-specifier). -/
def exSpec : List Es := [exDecl 0, .exportNamed [exI "x" 28 29] ⟨19, 37⟩,
  .node "ExportDefaultDeclaration" [exI "x" 53 54] ⟨38, 55⟩,
  exStmt (.assign "=" (exI "x" 56 57) (exOne 60) ⟨56, 61⟩) 56 62]
theorem ex_spec : checkTs (moduleProg exSpec) = .ok [⟨.base .state_invalid_export, ⟨28, 29⟩⟩,
    ⟨.base .state_invalid_export, ⟨53, 54⟩⟩] := by rfl
/-- The hypotheses `hres` and `hv` of `module_reference_iff`, and `Exports` for both forms. -/
theorem ex_spec_exports : Exports (moduleProg exSpec) ⟨28, 29⟩ ⟨4, 5⟩ [exState 8] ∧
    Exports (moduleProg exSpec) ⟨53, 54⟩ ⟨4, 5⟩ [exState 8] := by
  have hv : DeclaredVar (moduleProg exSpec) (exFrag exSpec[0]) "x" ⟨4, 5⟩ .let_ [exState 8]
      [exDecl 0] :=
    ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩
  exact ⟨.specifier (f := exFrag exSpec[1]) (.tail _ (.head _)) rfl (.inl rfl) rfl (.head _) rfl
      rfl hv,
    .default_ (f := exFrag exSpec[2]) (.tail _ (.tail _ (.head _))) rfl rfl rfl rfl rfl hv⟩

/-- `stateCall_of_free` for `$state.eager(1)` in a function: a call is a rune call from the syntax
    tree and the declared names (state.eager.anywhere). -/
example (c : UCode) : (⟨c, ⟨28, 34⟩⟩ : UDiag) ∉ ([] : List UDiag) :=
  anywhere (p := moduleProg exAny) (r := .stateEager) (f := exFrag exAny[1]) (by rfl)
    (stateCall_of_free (by rfl) ⟨.tail _ (.head _), .kid (.head _) (.kid (.tail _ (.head _))
      (.kid (.head _) (.refl _ _)))⟩ ⟨_, rfl⟩ rfl (by intro d hd; cases hd) (.inl rfl))
    (.inr rfl) rfl c

/-- `module_reassigned_iff` for `export let x = $state(1); function f() { x++; }`: the hypotheses
    hold, and the update in the function reassigns `x` (state.export.reassigned). -/
example : ∃ d, resolveIn (moduleProg [exExport, exUpdate]).erase.decls [outerScope] "x" = some d ∧
    d.sp = ⟨11, 12⟩ ∧ (∀ d' ∈ (moduleProg [exExport, exUpdate]).erase.decls, d'.name = "x" → d' = d) ∧
    Reassigned (moduleProg [exExport, exUpdate]).erase d.sp := by
  have hu : ∀ d' ∈ (moduleProg [exExport, exUpdate]).erase.decls, d'.name = "x" →
      some d' = resolveIn (moduleProg [exExport, exUpdate]).erase.decls [outerScope] "x" := by
    intro d' hd' hn
    rcases hd' with _ | ⟨_, _ | ⟨_, h⟩⟩
    · rfl
    · simp at hn
    · cases h
  refine ⟨_, rfl, rfl, fun d' h h1 => Option.some.inj (hu d' h h1), ?_⟩
  exact (module_reassigned_iff (by rfl) rfl
    (fun d' h h1 => Option.some.inj (hu d' h h1))).mpr
    ⟨⟨41, 42⟩, .inl ⟨exFrag exUpdate, _, _, _, ⟨.tail _ (.head _),
      .kid (.head _) (.kid (.head _) (.refl _ _))⟩, .head _, .inr ⟨_, rfl⟩⟩⟩

/-! ### Components -/

/-- The trees of the JavaScript fragments of the component `exComp`, by their position. -/
def exTree (stmts : List Es) (j : Js) : List Es :=
  match j.span.start with
  | 0 => stmts
  | 100 => [exI "c" 100 101]
  | 104 => [exState 104]
  | 120 => [exSnapshot 120]
  | 150 => [exI "x" 150 151]
  | _ => []
/-- A fragment of `exComp`. -/
def exJs (k : JsKind) (a b : Nat) : Js := ⟨k, ⟨a, b⟩, ""⟩
/-- The script of `exComp`. -/
def exScript (mod : Bool) : Script :=
  ⟨⟨0, 60⟩, if mod then [⟨"module", none, ⟨0, 0⟩⟩] else [], exJs .program 0 60, []⟩
/-- A script, instance or module, with the template
    `{@const c = $state(1)}{$state.snapshot(1)}<Input bind:value={x} />` (or without the const tag
    and the element). -/
def exComp (mod full : Bool) : Component where
  source := ""
  ts := false
  scripts := [exScript mod]
  styles := []
  options := []
  fragment := .expressionTag ⟨exJs .expression 120 138, ⟨119, 139⟩⟩ :: (if full then [
    .constTag ⟨exJs .pattern 100 101, exJs .expression 104 113, ⟨92, 114⟩⟩,
    .element ⟨.component, "Input", ⟨140, 145⟩, [.directive ⟨.bind, "value", [],
      some (.expression (exJs .expression 150 151) false ⟨149, 152⟩), ⟨146, 149⟩, ⟨146, 152⟩⟩], [],
      .selfClosing, ⟨139, 155⟩⟩]
    else [])

/-- The const tag is rejected and the snapshot accepted; the variable that the script exports with
    its declaration is reassigned by `bind:value={x}` (state.placement.const-tag,
    state.snapshot.anywhere, state.export.instance-script, state.export.module-script). -/
theorem ex_component (mod : Bool) :
    checkTs (componentProg (exTree [exExport]) none (exComp mod true)) = .ok [
      ⟨.base .state_invalid_placement, ⟨104, 110⟩⟩, ⟨.base .state_invalid_export, ⟨11, 12⟩⟩] := by
  cases mod <;> rfl
/-- Without the binding the export is accepted, also with the specifier `export { x as y }`
    (state.export.instance-script, state.export.not-reassigned). -/
theorem ex_component_ok (mod : Bool) : checkTs (componentProg (exTree [exExport,
    .exportNamed [exI "x" 48 49] ⟨40, 58⟩]) none (exComp mod false)) = .ok [] := by
  cases mod <;> rfl
example : instanceScript (exComp false true) = some (exScript false) ∧
    moduleScript (exComp true true) = some (exScript true) := ⟨rfl, rfl⟩
example : NodeIn (exComp false true).fragment
    (.constTag ⟨exJs .pattern 100 101, exJs .expression 104 113, ⟨92, 114⟩⟩) :=
  .here (.tail _ (.head _))
example : (componentProg (exTree [exExport]) none (exComp false true)).erase.runeAt ⟨104, 110⟩ =
    true := rfl

end Examples

end SvelteStatic.Pkg04State02
