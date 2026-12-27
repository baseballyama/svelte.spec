/-
  Annex D.5 (SvelteStatic), work package 00-front-16: the abstract syntax with moved positions
  (sec-grammar-notation-abstract-syntax, notation.tests.whitespace-insignificant), for the recursive
  types: nodes, style sheets and ECMAScript syntax trees. `param_type` defines the function for the
  other types.
-/
import SvelteStatic.Pkg00Front16Core
import SvelteStatic.LateCommand

set_option linter.unusedVariables false

namespace SvelteStatic.Pkg00Front16

open SvelteCore

param_type SvelteCore.Js SvelteCore.Ident SvelteCore.AttrItem SvelteCore.Text SvelteCore.Comment
  SvelteCore.ExpressionTag SvelteCore.HtmlTag SvelteCore.RenderTag SvelteCore.ConstTag SvelteCore.DebugTag
  SvelteCore.DeclarationTag SvelteCore.CssDeclaration

mutual
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.Node (σ : Mv) : _root_.SvelteCore.Node → _root_.SvelteCore.Node
  | .text t => .text (A.SvelteCore.Text σ t)
  | .comment t => .comment (A.SvelteCore.Comment σ t)
  | .expressionTag t => .expressionTag (A.SvelteCore.ExpressionTag σ t)
  | .element t => .element (A.SvelteCore.Element σ t)
  | .ifBlock t => .ifBlock (A.SvelteCore.IfBlock σ t)
  | .eachBlock t => .eachBlock (A.SvelteCore.EachBlock σ t)
  | .awaitBlock t => .awaitBlock (A.SvelteCore.AwaitBlock σ t)
  | .keyBlock t => .keyBlock (A.SvelteCore.KeyBlock σ t)
  | .snippetBlock t => .snippetBlock (A.SvelteCore.SnippetBlock σ t)
  | .htmlTag t => .htmlTag (A.SvelteCore.HtmlTag σ t)
  | .renderTag t => .renderTag (A.SvelteCore.RenderTag σ t)
  | .constTag t => .constTag (A.SvelteCore.ConstTag σ t)
  | .debugTag t => .debugTag (A.SvelteCore.DebugTag σ t)
  | .declarationTag t => .declarationTag (A.SvelteCore.DeclarationTag σ t)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.Element (σ : Mv) : _root_.SvelteCore.Element → _root_.SvelteCore.Element
  | .mk form name nameSpan attributes children ending span => .mk form name (A.SvelteCore.Span σ nameSpan) (attributes.map (A.SvelteCore.AttrItem σ)) (AL.SvelteCore.Node σ children) ending (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.IfBranch (σ : Mv) : _root_.SvelteCore.IfBranch → _root_.SvelteCore.IfBranch
  | .mk test body span => .mk (A.SvelteCore.Js σ test) (AL.SvelteCore.Node σ body) (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.IfBlock (σ : Mv) : _root_.SvelteCore.IfBlock → _root_.SvelteCore.IfBlock
  | .mk branches alternate span => .mk (AL.SvelteCore.IfBranch σ branches) (AOL.SvelteCore.Node σ alternate) (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.EachBlock (σ : Mv) : _root_.SvelteCore.EachBlock → _root_.SvelteCore.EachBlock
  | .mk expression context index key body fallback span => .mk (A.SvelteCore.Js σ expression) (context.map (A.SvelteCore.Js σ)) (index.map (A.SvelteCore.Ident σ)) (key.map (A.SvelteCore.Js σ)) (AL.SvelteCore.Node σ body) (AOL.SvelteCore.Node σ fallback) (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.AwaitClause (σ : Mv) : _root_.SvelteCore.AwaitClause → _root_.SvelteCore.AwaitClause
  | .mk pattern body inOpeningTag span => .mk (pattern.map (A.SvelteCore.Js σ)) (AL.SvelteCore.Node σ body) inOpeningTag (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.AwaitBlock (σ : Mv) : _root_.SvelteCore.AwaitBlock → _root_.SvelteCore.AwaitBlock
  | .mk expression pending thenClause catchClause span => .mk (A.SvelteCore.Js σ expression) (AOL.SvelteCore.Node σ pending) (AO.SvelteCore.AwaitClause σ thenClause) (AO.SvelteCore.AwaitClause σ catchClause) (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.KeyBlock (σ : Mv) : _root_.SvelteCore.KeyBlock → _root_.SvelteCore.KeyBlock
  | .mk expression body span => .mk (A.SvelteCore.Js σ expression) (AL.SvelteCore.Node σ body) (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def A.SvelteCore.SnippetBlock (σ : Mv) : _root_.SvelteCore.SnippetBlock → _root_.SvelteCore.SnippetBlock
  | .mk name typeParameters parameters body span => .mk (A.SvelteCore.Ident σ name) typeParameters (A.SvelteCore.Js σ parameters) (AL.SvelteCore.Node σ body) (A.SvelteCore.Span σ span)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def AL.SvelteCore.IfBranch (σ : Mv) : List _root_.SvelteCore.IfBranch → List _root_.SvelteCore.IfBranch
  | [] => []
  | x :: l => A.SvelteCore.IfBranch σ x :: AL.SvelteCore.IfBranch σ l
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def AL.SvelteCore.Node (σ : Mv) : List _root_.SvelteCore.Node → List _root_.SvelteCore.Node
  | [] => []
  | x :: l => A.SvelteCore.Node σ x :: AL.SvelteCore.Node σ l
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def AO.SvelteCore.AwaitClause (σ : Mv) : Option _root_.SvelteCore.AwaitClause → Option _root_.SvelteCore.AwaitClause
  | none => none
  | some x => some (A.SvelteCore.AwaitClause σ x)
/-- A node, or a part of one, with moved positions (sec-fragments-syntax). -/
def AOL.SvelteCore.Node (σ : Mv) : Option (List _root_.SvelteCore.Node) → Option (List _root_.SvelteCore.Node)
  | none => none
  | some x => some (AL.SvelteCore.Node σ x)
end

attribute [act_simp] A.SvelteCore.Node A.SvelteCore.Element A.SvelteCore.IfBranch A.SvelteCore.IfBlock A.SvelteCore.EachBlock A.SvelteCore.AwaitClause A.SvelteCore.AwaitBlock A.SvelteCore.KeyBlock A.SvelteCore.SnippetBlock

@[act_simp] theorem AL.SvelteCore.IfBranch_map (σ : Mv) (l : List _root_.SvelteCore.IfBranch) : AL.SvelteCore.IfBranch σ l = l.map (A.SvelteCore.IfBranch σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteCore.IfBranch, List.map_cons, ih]
@[act_simp] theorem AL.SvelteCore.Node_map (σ : Mv) (l : List _root_.SvelteCore.Node) : AL.SvelteCore.Node σ l = l.map (A.SvelteCore.Node σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteCore.Node, List.map_cons, ih]
@[act_simp] theorem AO.SvelteCore.AwaitClause_map (σ : Mv) (l : Option _root_.SvelteCore.AwaitClause) : AO.SvelteCore.AwaitClause σ l = l.map (A.SvelteCore.AwaitClause σ) := by
  cases l <;> rfl
@[act_simp] theorem AOL.SvelteCore.Node_map (σ : Mv) (l : Option (List _root_.SvelteCore.Node)) :
    AOL.SvelteCore.Node σ l = l.map (List.map (A.SvelteCore.Node σ)) := by
  cases l <;> simp only [AOL.SvelteCore.Node, AL.SvelteCore.Node_map, Option.map_some, Option.map_none]

mutual
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssSimpleSelector (σ : Mv) : _root_.SvelteCore.CssSimpleSelector → _root_.SvelteCore.CssSimpleSelector
  | .nesting s => .nesting (A.SvelteCore.Span σ s)
  | .type n ns s => .type n ns (A.SvelteCore.Span σ s)
  | .id n s => .id n (A.SvelteCore.Span σ s)
  | .class_ n s => .class_ n (A.SvelteCore.Span σ s)
  | .attribute n m v f s => .attribute n m v f (A.SvelteCore.Span σ s)
  | .pseudoClass n a s => .pseudoClass n (AO.SvelteCore.CssSelectorList σ a) (A.SvelteCore.Span σ s)
  | .pseudoElement n a s => .pseudoElement n (AO.SvelteCore.CssSelectorList σ a) (A.SvelteCore.Span σ s)
  | .nth t s => .nth t (A.SvelteCore.Span σ s)
  | .percentage t s => .percentage t (A.SvelteCore.Span σ s)
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssRelativeSelector (σ : Mv) : _root_.SvelteCore.CssRelativeSelector → _root_.SvelteCore.CssRelativeSelector
  | .mk combinator selectors span => .mk combinator (AL.SvelteCore.CssSimpleSelector σ selectors) (A.SvelteCore.Span σ span)
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssComplexSelector (σ : Mv) : _root_.SvelteCore.CssComplexSelector → _root_.SvelteCore.CssComplexSelector
  | .mk relatives span => .mk (AL.SvelteCore.CssRelativeSelector σ relatives) (A.SvelteCore.Span σ span)
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssSelectorList (σ : Mv) : _root_.SvelteCore.CssSelectorList → _root_.SvelteCore.CssSelectorList
  | .mk selectors span => .mk (AL.SvelteCore.CssComplexSelector σ selectors) (A.SvelteCore.Span σ span)
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def AL.SvelteCore.CssComplexSelector (σ : Mv) : List _root_.SvelteCore.CssComplexSelector → List _root_.SvelteCore.CssComplexSelector
  | [] => []
  | x :: l => A.SvelteCore.CssComplexSelector σ x :: AL.SvelteCore.CssComplexSelector σ l
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def AL.SvelteCore.CssRelativeSelector (σ : Mv) : List _root_.SvelteCore.CssRelativeSelector → List _root_.SvelteCore.CssRelativeSelector
  | [] => []
  | x :: l => A.SvelteCore.CssRelativeSelector σ x :: AL.SvelteCore.CssRelativeSelector σ l
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def AL.SvelteCore.CssSimpleSelector (σ : Mv) : List _root_.SvelteCore.CssSimpleSelector → List _root_.SvelteCore.CssSimpleSelector
  | [] => []
  | x :: l => A.SvelteCore.CssSimpleSelector σ x :: AL.SvelteCore.CssSimpleSelector σ l
/-- A selector with moved positions (sec-style-sheet-abstract-syntax). -/
def AO.SvelteCore.CssSelectorList (σ : Mv) : Option _root_.SvelteCore.CssSelectorList → Option _root_.SvelteCore.CssSelectorList
  | none => none
  | some x => some (A.SvelteCore.CssSelectorList σ x)
end

attribute [act_simp] A.SvelteCore.CssSimpleSelector A.SvelteCore.CssRelativeSelector A.SvelteCore.CssComplexSelector A.SvelteCore.CssSelectorList

@[act_simp] theorem AL.SvelteCore.CssComplexSelector_map (σ : Mv) (l : List _root_.SvelteCore.CssComplexSelector) : AL.SvelteCore.CssComplexSelector σ l = l.map (A.SvelteCore.CssComplexSelector σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteCore.CssComplexSelector, List.map_cons, ih]
@[act_simp] theorem AL.SvelteCore.CssRelativeSelector_map (σ : Mv) (l : List _root_.SvelteCore.CssRelativeSelector) : AL.SvelteCore.CssRelativeSelector σ l = l.map (A.SvelteCore.CssRelativeSelector σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteCore.CssRelativeSelector, List.map_cons, ih]
@[act_simp] theorem AL.SvelteCore.CssSimpleSelector_map (σ : Mv) (l : List _root_.SvelteCore.CssSimpleSelector) : AL.SvelteCore.CssSimpleSelector σ l = l.map (A.SvelteCore.CssSimpleSelector σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteCore.CssSimpleSelector, List.map_cons, ih]
@[act_simp] theorem AO.SvelteCore.CssSelectorList_map (σ : Mv) (l : Option _root_.SvelteCore.CssSelectorList) : AO.SvelteCore.CssSelectorList σ l = l.map (A.SvelteCore.CssSelectorList σ) := by
  cases l <;> rfl

mutual
/-- An item of a style sheet with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssNode (σ : Mv) : _root_.SvelteCore.CssNode → _root_.SvelteCore.CssNode
  | .rule r => .rule (A.SvelteCore.CssRule σ r)
  | .atRule a => .atRule (A.SvelteCore.CssAtRule σ a)
  | .declaration d => .declaration (A.SvelteCore.CssDeclaration σ d)
/-- An item of a style sheet with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssRule (σ : Mv) : _root_.SvelteCore.CssRule → _root_.SvelteCore.CssRule
  | .mk prelude block span => .mk (A.SvelteCore.CssSelectorList σ prelude) (AL.SvelteCore.CssNode σ block) (A.SvelteCore.Span σ span)
/-- An item of a style sheet with moved positions (sec-style-sheet-abstract-syntax). -/
def A.SvelteCore.CssAtRule (σ : Mv) : _root_.SvelteCore.CssAtRule → _root_.SvelteCore.CssAtRule
  | .mk name prelude block span => .mk name prelude (AOL.SvelteCore.CssNode σ block) (A.SvelteCore.Span σ span)
/-- An item of a style sheet with moved positions (sec-style-sheet-abstract-syntax). -/
def AL.SvelteCore.CssNode (σ : Mv) : List _root_.SvelteCore.CssNode → List _root_.SvelteCore.CssNode
  | [] => []
  | x :: l => A.SvelteCore.CssNode σ x :: AL.SvelteCore.CssNode σ l
/-- An item of a style sheet with moved positions (sec-style-sheet-abstract-syntax). -/
def AOL.SvelteCore.CssNode (σ : Mv) : Option (List _root_.SvelteCore.CssNode) → Option (List _root_.SvelteCore.CssNode)
  | none => none
  | some x => some (AL.SvelteCore.CssNode σ x)
end

attribute [act_simp] A.SvelteCore.CssNode A.SvelteCore.CssRule A.SvelteCore.CssAtRule

@[act_simp] theorem AL.SvelteCore.CssNode_map (σ : Mv) (l : List _root_.SvelteCore.CssNode) : AL.SvelteCore.CssNode σ l = l.map (A.SvelteCore.CssNode σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteCore.CssNode, List.map_cons, ih]
@[act_simp] theorem AOL.SvelteCore.CssNode_map (σ : Mv) (l : Option (List _root_.SvelteCore.CssNode)) :
    AOL.SvelteCore.CssNode σ l = l.map (List.map (A.SvelteCore.CssNode σ)) := by
  cases l <;> simp only [AOL.SvelteCore.CssNode, AL.SvelteCore.CssNode_map, Option.map_some, Option.map_none]

mutual
/-- An ECMAScript syntax tree with moved positions (sec-annex-d-static-es). -/
def A.SvelteStatic.Es.Es (σ : Mv) : _root_.SvelteStatic.Es.Es → _root_.SvelteStatic.Es.Es
  | .ident name_ sp_ => .ident name_ (A.SvelteCore.Span σ sp_)
  | .leaf type_ sp_ => .leaf type_ (A.SvelteCore.Span σ sp_)
  | .lit lit_ sp_ => .lit lit_ (A.SvelteCore.Span σ sp_)
  | .node type_ kids_ sp_ => .node type_ (AL.SvelteStatic.Es.Es σ kids_) (A.SvelteCore.Span σ sp_)
  | .call callee_ args_ optional_ sp_ => .call (A.SvelteStatic.Es.Es σ callee_) (AL.SvelteStatic.Es.Es σ args_) optional_ (A.SvelteCore.Span σ sp_)
  | .new callee_ args_ sp_ => .new (A.SvelteStatic.Es.Es σ callee_) (AL.SvelteStatic.Es.Es σ args_) (A.SvelteCore.Span σ sp_)
  | .member object_ property_ key_ sp_ => .member (A.SvelteStatic.Es.Es σ object_) (AL.SvelteStatic.Es.Es σ property_) key_ (A.SvelteCore.Span σ sp_)
  | .assign operator_ target_ value_ sp_ => .assign operator_ (A.SvelteStatic.Es.Es σ target_) (A.SvelteStatic.Es.Es σ value_) (A.SvelteCore.Span σ sp_)
  | .update target_ sp_ => .update (A.SvelteStatic.Es.Es σ target_) (A.SvelteCore.Span σ sp_)
  | .await arg_ sp_ => .await (A.SvelteStatic.Es.Es σ arg_) (A.SvelteCore.Span σ sp_)
  | .func kind_ name_ params_ body_ exprBody_ sp_ => .func kind_ (name_.map (A.SvelteCore.Ident σ)) (AL.SvelteStatic.Es.Es σ params_) (AL.SvelteStatic.Es.Es σ body_) exprBody_ (A.SvelteCore.Span σ sp_)
  | .cls decl_ name_ superClass_ members_ sp_ => .cls decl_ (name_.map (A.SvelteCore.Ident σ)) (AL.SvelteStatic.Es.Es σ superClass_) (AL.SvelteStatic.Es.Es σ members_) (A.SvelteCore.Span σ sp_)
  | .field static_ key_ keyExpr_ value_ sp_ => .field static_ key_ (AL.SvelteStatic.Es.Es σ keyExpr_) (AL.SvelteStatic.Es.Es σ value_) (A.SvelteCore.Span σ sp_)
  | .method kind_ static_ key_ keyExpr_ fn_ sp_ => .method kind_ static_ key_ (AL.SvelteStatic.Es.Es σ keyExpr_) (A.SvelteStatic.Es.Es σ fn_) (A.SvelteCore.Span σ sp_)
  | .staticBlock body_ sp_ => .staticBlock (AL.SvelteStatic.Es.Es σ body_) (A.SvelteCore.Span σ sp_)
  | .objectPat props_ sp_ => .objectPat (AL.SvelteStatic.Es.Es σ props_) (A.SvelteCore.Span σ sp_)
  | .arrayPat elems_ sp_ => .arrayPat (AL.SvelteStatic.Es.Es σ elems_) (A.SvelteCore.Span σ sp_)
  | .property keyExpr_ value_ sp_ => .property (AL.SvelteStatic.Es.Es σ keyExpr_) (A.SvelteStatic.Es.Es σ value_) (A.SvelteCore.Span σ sp_)
  | .defaultVal target_ value_ sp_ => .defaultVal (A.SvelteStatic.Es.Es σ target_) (A.SvelteStatic.Es.Es σ value_) (A.SvelteCore.Span σ sp_)
  | .rest arg_ sp_ => .rest (A.SvelteStatic.Es.Es σ arg_) (A.SvelteCore.Span σ sp_)
  | .varDecl kind_ decls_ sp_ => .varDecl kind_ (AL.SvelteStatic.Es.Es σ decls_) (A.SvelteCore.Span σ sp_)
  | .declarator target_ init_ sp_ => .declarator (A.SvelteStatic.Es.Es σ target_) (AL.SvelteStatic.Es.Es σ init_) (A.SvelteCore.Span σ sp_)
  | .block body_ sp_ => .block (AL.SvelteStatic.Es.Es σ body_) (A.SvelteCore.Span σ sp_)
  | .forStmt head_ body_ sp_ => .forStmt (AL.SvelteStatic.Es.Es σ head_) (A.SvelteStatic.Es.Es σ body_) (A.SvelteCore.Span σ sp_)
  | .forInOf isAwait_ left_ right_ body_ sp_ => .forInOf isAwait_ (A.SvelteStatic.Es.Es σ left_) (A.SvelteStatic.Es.Es σ right_) (A.SvelteStatic.Es.Es σ body_) (A.SvelteCore.Span σ sp_)
  | .catchClause param_ body_ sp_ => .catchClause (AL.SvelteStatic.Es.Es σ param_) (AL.SvelteStatic.Es.Es σ body_) (A.SvelteCore.Span σ sp_)
  | .switchStmt disc_ cases_ sp_ => .switchStmt (A.SvelteStatic.Es.Es σ disc_) (AL.SvelteStatic.Es.Es σ cases_) (A.SvelteCore.Span σ sp_)
  | .labeled dollar_ body_ sp_ => .labeled dollar_ (A.SvelteStatic.Es.Es σ body_) (A.SvelteCore.Span σ sp_)
  | .importDecl source_ specs_ imported_ sp_ => .importDecl source_ (specs_.map fun p => (A.SvelteCore.Ident σ p.1, p.2)) imported_ (A.SvelteCore.Span σ sp_)
  | .exportNamed locals_ sp_ => .exportNamed (AL.SvelteStatic.Es.Es σ locals_) (A.SvelteCore.Span σ sp_)
/-- An ECMAScript syntax tree with moved positions (sec-annex-d-static-es). -/
def AL.SvelteStatic.Es.Es (σ : Mv) : List _root_.SvelteStatic.Es.Es → List _root_.SvelteStatic.Es.Es
  | [] => []
  | x :: l => A.SvelteStatic.Es.Es σ x :: AL.SvelteStatic.Es.Es σ l
end

attribute [act_simp] A.SvelteStatic.Es.Es

@[act_simp] theorem AL.SvelteStatic.Es.Es_map (σ : Mv) (l : List _root_.SvelteStatic.Es.Es) : AL.SvelteStatic.Es.Es σ l = l.map (A.SvelteStatic.Es.Es σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteStatic.Es.Es, List.map_cons, ih]

end SvelteStatic.Pkg00Front16
