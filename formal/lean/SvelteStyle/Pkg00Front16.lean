/-
  Annex D.8 (SvelteStyle), work package 00-front-16: **the styles of two source texts that differ only in the
  white space of `_` and `__`** (notation.tests.whitespace-insignificant).

  `cssOf` is the analysis of a component read from its source text (sec-css-selector-analysis, sec-prunestylesheet,
  sec-effective-selector, sec-css-keyframes-effective): `cssFullRun`, which the command `css-full` runs, for the
  style sheet of the abstract syntax (`sheetInput`) and the template of the abstract syntax (`template`).
  The selectors of the analysis are identified by their place in the document order (`numItems`), not by their
  position in the source text, so that the output names the same selector in the same way for both texts.
-/
import SvelteSyntax.Pkg00Front16Words
import SvelteStatic.Pkg00Front16Component
import SvelteStyle.Pkg17Styling01
import SvelteStyle.FullCommand

namespace SvelteStyle.Pkg00Front16

open SvelteStyle SvelteCore SvelteSyntax SvelteSyntax.Pkg00Front16
open SvelteStyle.Pkg17Styling01 (ofSimple ofSimples ofArgs ofComplexes ofRelatives ofNode ofNodes ofSheet)
open SvelteStatic.Pkg00Front16 (Mv)

/-! ## Selectors in document order -/

mutual
/-- A simple selector whose complex and relative selectors are numbered from `k`, with an An+B expression
    without its white space (sec-style-sheet-syntax-selectors), and the next number. -/
def numSimple (k : Nat) : Simple → Simple × Nat
  | .pc n a => let r := numArgs k a; (.pc n r.1, r.2)
  | .pe n a => let r := numArgs k a; (.pe n r.1, r.2)
  | .nth t => (.nth (noWs t), k)
  | s => (s, k)
/-- `numSimple` for a compound selector. -/
def numSimples (k : Nat) : List Simple → List Simple × Nat
  | [] => ([], k)
  | s :: ss => let r := numSimple k s; let q := numSimples r.2 ss; (r.1 :: q.1, q.2)
/-- `numSimple` for the arguments of a pseudo-class or a pseudo-element. -/
def numArgs (k : Nat) : Option (List Cx) → Option (List Cx) × Nat
  | none => (none, k)
  | some cs => let r := numCxs k cs; (some r.1, r.2)
/-- A complex selector gets the number `k` (sec-prunestylesheet). -/
def numCx (k : Nat) : Cx → Cx × Nat
  | ⟨_, rs⟩ => let r := numRels (k + 1) rs; (⟨k, r.1⟩, r.2)
/-- `numCx` for a selector list. -/
def numCxs (k : Nat) : List Cx → List Cx × Nat
  | [] => ([], k)
  | s :: ss => let r := numCx k s; let q := numCxs r.2 ss; (r.1 :: q.1, q.2)
/-- A relative selector gets the number `k` (sec-applyselector). -/
def numRel (k : Nat) : Rel → Rel × Nat
  | ⟨_, c, ss⟩ => let r := numSimples (k + 1) ss; (⟨k, c, r.1⟩, r.2)
/-- `numRel` for a complex selector. -/
def numRels (k : Nat) : List Rel → List Rel × Nat
  | [] => ([], k)
  | s :: ss => let r := numRel k s; let q := numRels r.2 ss; (r.1 :: q.1, q.2)
end

mutual
/-- An item of a style sheet whose selectors are numbered from `k` in document order. -/
def numItem (k : Nat) : Item → Item × Nat
  | .rule s b => let r := numCxs k s; let q := numItems r.2 b; (.rule r.1 q.1, q.2)
  | .at n p b => let r := numBlock k b; (.at n p r.1, r.2)
  | .decl p v => (.decl p v, k)
/-- `numItem` for a list. -/
def numItems (k : Nat) : List Item → List Item × Nat
  | [] => ([], k)
  | s :: ss => let r := numItem k s; let q := numItems r.2 ss; (r.1 :: q.1, q.2)
/-- `numItem` for the block of an at-rule. -/
def numBlock (k : Nat) : Option (List Item) → Option (List Item) × Nat
  | none => (none, k)
  | some b => let r := numItems k b; (some r.1, r.2)
end

theorem noWs_idem (s : String) : noWs (noWs s) = noWs s := by
  simp [noWs, List.filter_filter]

mutual
theorem simple_w (k : Nat) : ∀ s : CssSimpleSelector, numSimple k (ofSimple (wSimple s)) = numSimple k (ofSimple s)
  | .nesting _ | .type _ _ _ | .id _ _ | .class_ _ _ | .attribute _ _ _ _ _ | .percentage _ _ => by
    simp only [wSimple, ofSimple, numSimple]
  | .nth t _ => by simp only [wSimple, ofSimple, numSimple, noWs_idem]
  | .pseudoClass _ a _ | .pseudoElement _ a _ => by simp only [wSimple, ofSimple, numSimple, args_w k a]
theorem simples_w (k : Nat) : ∀ s : List CssSimpleSelector,
    numSimples k (ofSimples (wSimples s)) = numSimples k (ofSimples s)
  | [] => rfl
  | s :: ss => by simp only [wSimples, ofSimples, numSimples, simple_w k s, simples_w _ ss]
theorem args_w (k : Nat) : ∀ s : Option CssSelectorList, numArgs k (ofArgs (wArgs s)) = numArgs k (ofArgs s)
  | none => rfl
  | some ⟨cs, _⟩ => by simp only [wArgs, wList, ofArgs, numArgs, complexes_w k cs]
theorem complexes_w (k : Nat) : ∀ s : List CssComplexSelector,
    numCxs k (ofComplexes (wComplexes s)) = numCxs k (ofComplexes s)
  | [] => rfl
  | ⟨rs, _⟩ :: ss => by
    simp only [wComplexes, wComplex, ofComplexes, numCxs, numCx, relatives_w _ rs, complexes_w _ ss]
theorem relatives_w (k : Nat) : ∀ s : List CssRelativeSelector,
    numRels k (ofRelatives (wRelatives s)) = numRels k (ofRelatives s)
  | [] => rfl
  | ⟨_, l, _⟩ :: ss => by
    simp only [wRelatives, wRelative, ofRelatives, numRels, numRel, simples_w _ l, relatives_w _ ss]
end

mutual
theorem node_w (k : Nat) : ∀ s : CssNode, numItem k (ofNode (wNode s)) = numItem k (ofNode s)
  | .rule ⟨⟨cs, _⟩, b, _⟩ => by simp only [wNode, wList, ofNode, numItem, complexes_w k cs, nodes_w _ b]
  | .atRule ⟨_, _, none, _⟩ => by simp only [wNode, wBlock, ofNode]
  | .atRule ⟨_, _, some b, _⟩ => by simp only [wNode, wBlock, ofNode, numItem, numBlock, nodes_w k b]
  | .declaration ⟨_, _, _⟩ => by simp only [wNode, ofNode]
theorem nodes_w (k : Nat) : ∀ s : List CssNode, numItems k (ofNodes (wNodes s)) = numItems k (ofNodes s)
  | [] => rfl
  | s :: ss => by simp only [wNodes, ofNodes, numItems, node_w k s, nodes_w _ ss]
end

/-- **The style sheet as the analysis takes it** (sec-style-sheet-abstract-syntax, sec-prunestylesheet): `ofSheet`
    of the abstract syntax, with the selectors identified by their number in document order. -/
def sheetInput (s : StyleSheet) : List Item := (numItems 0 (ofSheet s)).1

/-- The input of the analysis depends on the names and texts of the style sheet only. -/
theorem sheetInput_w (s : StyleSheet) : sheetInput (wSheet s) = sheetInput s :=
  congrArg Prod.fst (nodes_w 0 s.children)

/-! ## The template -/

/-- The value of an attribute (sec-attribute-values); `ans` gives the form of an expression by its text
    (sec-possibleattributevalues step 1). -/
def value (ans : String → GExpr) : AttrValue → AVal
  | .boolean => .none
  | .expression e _ _ => .chunks [.expr (ans e.text) ""]
  | .chunks _ [.text _ d _] => .text d
  | .chunks _ cs => .chunks (cs.map fun
      | .text _ d _ => .text d
      | .expression e _ => .expr (ans e.text) "")

/-- An item of a start tag, if AttributeMightMatch looks at it (sec-attributemightmatch). -/
def attr (ans : String → GExpr) : AttrItem → Option Attr
  | .attribute a => some (.attr a.name (value ans a.value))
  | .spread _ _ => some (.spread [])
  | .directive d => match d.kind with
    | .class_ => some (.classDir d.name true)
    | .style => some (.styleDir d.name)
    | .bind => some (.bind d.name)
    | _ => none
  | .attach _ _ => none

mutual
/-- A node of the template as the analysis takes it (sec-css-analysis-template): elements get the numbers 0,
    a snippet block is read as a component and a render tag as unknown content. -/
def node (ans : String → GExpr) : SvelteCore.Node → SvelteStyle.Node
  | .element e => elem ans e
  | .ifBlock ⟨bs, a, _⟩ => .cond (branches ans bs ++ [opt ans a]) 0
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => .each (nodes ans b) (opt ans f) 1
  | .awaitBlock ⟨_, p, t, c, _⟩ => .cond [opt ans p, clause ans t, clause ans c] 0
  | .keyBlock ⟨_, b, _⟩ => .cond [some (nodes ans b)] 0
  | .snippetBlock ⟨_, _, _, b, _⟩ => .comp (nodes ans b)
  | .htmlTag _ | .renderTag _ => .html
  | .text _ | .comment _ | .expressionTag _ | .constTag _ | .debugTag _ | .declarationTag _ => .text
/-- `node` for a fragment. -/
def nodes (ans : String → GExpr) : List SvelteCore.Node → List SvelteStyle.Node
  | [] => []
  | n :: ns => node ans n :: nodes ans ns
/-- `node` for an optional fragment. -/
def opt (ans : String → GExpr) : Option (List SvelteCore.Node) → Option (List SvelteStyle.Node)
  | none => none
  | some ns => some (nodes ans ns)
/-- `node` for a clause of an await block. -/
def clause (ans : String → GExpr) : Option AwaitClause → Option (List SvelteStyle.Node)
  | none => none
  | some ⟨_, b, _, _⟩ => some (nodes ans b)
/-- `node` for the branches of an if block. -/
def branches (ans : String → GExpr) : List IfBranch → List (Option (List SvelteStyle.Node))
  | [] => []
  | ⟨_, b, _⟩ :: bs => some (nodes ans b) :: branches ans bs
/-- An element of the template: a regular element, `svelte:element`, or a component or another special
    element (sec-classifyelement). -/
def elem (ans : String → GExpr) : Element → SvelteStyle.Node
  | ⟨f, n, _, as, cs, _, _⟩ => match f with
    | .regular => .el 0 n (as.filterMap (attr ans)) (nodes ans cs)
    | .special .element => .dyn 0 (some "div") (as.filterMap (attr ans)) (nodes ans cs)
    | _ => .comp (nodes ans cs)
end

mutual
/-- A node whose elements are numbered from `k` in document order, and the next number. -/
def numNode (k : Nat) : SvelteStyle.Node → SvelteStyle.Node × Nat
  | .el _ t as ks => let r := numNodes (k + 1) ks; (.el k t as r.1, r.2)
  | .dyn _ t as ks => let r := numNodes (k + 1) ks; (.dyn k t as r.1, r.2)
  | .cond fs p => let r := numFrags k fs; (.cond r.1 p, r.2)
  | .each b a c => let r := numNodes k b; let q := numOpt r.2 a; (.each r.1 q.1 c, q.2)
  | .comp ks => let r := numNodes k ks; (.comp r.1, r.2)
  | .root ks => let r := numNodes k ks; (.root r.1, r.2)
  | .html => (.html, k)
  | .text => (.text, k)
/-- `numNode` for a fragment. -/
def numNodes (k : Nat) : List SvelteStyle.Node → List SvelteStyle.Node × Nat
  | [] => ([], k)
  | n :: ns => let r := numNode k n; let q := numNodes r.2 ns; (r.1 :: q.1, q.2)
/-- `numNode` for an optional fragment. -/
def numOpt (k : Nat) : Option (List SvelteStyle.Node) → Option (List SvelteStyle.Node) × Nat
  | none => (none, k)
  | some ns => let r := numNodes k ns; (some r.1, r.2)
/-- `numNode` for the fragments of a block. -/
def numFrags (k : Nat) : List (Option (List SvelteStyle.Node)) → List (Option (List SvelteStyle.Node)) × Nat
  | [] => ([], k)
  | n :: ns => let r := numOpt k n; let q := numFrags r.2 ns; (r.1 :: q.1, q.2)
end

/-- The template of a component as the analysis takes it (sec-css-analysis-template). -/
def template (ans : String → GExpr) (c : Component) : List SvelteStyle.Node := (numNodes 0 (nodes ans c.fragment)).1

section
variable (σ : Mv) (ans : String → GExpr)
open SvelteStatic.Pkg00Front16

theorem value_m (v : AttrValue) : value ans (A.SvelteCore.AttrValue σ v) = value ans v := by
  cases v with
  | boolean => rfl
  | expression e _ _ => rfl
  | chunks q cs =>
    have h : ∀ l : List SvelteCore.Chunk, (l.map (A.SvelteCore.Chunk σ)).map (fun
        | .text _ d _ => Chunk.text d
        | .expression e _ => Chunk.expr (ans e.text) "") = l.map (fun
        | .text _ d _ => Chunk.text d
        | .expression e _ => Chunk.expr (ans e.text) "") := by
      intro l; rw [List.map_map]; refine List.map_congr_left fun c _ => ?_; cases c <;> rfl
    match cs with
    | [] => rfl
    | [.text _ _ _] => rfl
    | [.expression _ _] => rfl
    | a :: b :: cs =>
      have := h (a :: b :: cs)
      cases a <;> exact congrArg AVal.chunks this

theorem attr_m (a : AttrItem) : attr ans (A.SvelteCore.AttrItem σ a) = attr ans a := by
  cases a with
  | «attribute» a => exact congrArg (fun v => some (Attr.attr a.name v)) (value_m σ ans a.value)
  | directive d => obtain ⟨k, _, _, _, _, _⟩ := d; cases k <;> rfl
  | _ => rfl

theorem attrs_m (as : List AttrItem) :
    (as.map (A.SvelteCore.AttrItem σ)).filterMap (attr ans) = as.filterMap (attr ans) := by
  rw [List.filterMap_map]
  exact congrArg (List.filterMap · as) (funext fun a => attr_m σ ans a)

mutual
/-- The template of the analysis reads no position (sec-css-analysis-template). -/
theorem node_m : ∀ n, node ans (A.SvelteCore.Node σ n) = node ans n
  | .element e => by simp only [A.SvelteCore.Node, node, elem_m e]
  | .ifBlock ⟨bs, a, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.IfBlock, node, branches_m bs, opt_m a]
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.EachBlock, node, nodes_m b, opt_m f]
  | .awaitBlock ⟨_, p, t, c, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.AwaitBlock, node, opt_m p, clause_m t, clause_m c]
  | .keyBlock ⟨_, b, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.KeyBlock, node, nodes_m b]
  | .snippetBlock ⟨_, _, _, b, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.SnippetBlock, node, nodes_m b]
  | .htmlTag _ | .renderTag _ | .text _ | .comment _ | .expressionTag _ | .constTag _ | .debugTag _
  | .declarationTag _ => by simp only [A.SvelteCore.Node, node]
theorem nodes_m : ∀ ns, nodes ans (AL.SvelteCore.Node σ ns) = nodes ans ns
  | [] => by simp only [AL.SvelteCore.Node]
  | n :: ns => by simp only [AL.SvelteCore.Node, nodes, node_m n, nodes_m ns]
theorem opt_m : ∀ o, opt ans (AOL.SvelteCore.Node σ o) = opt ans o
  | none => by simp only [AOL.SvelteCore.Node]
  | some ns => by simp only [AOL.SvelteCore.Node, opt, nodes_m ns]
theorem clause_m : ∀ o, clause ans (AO.SvelteCore.AwaitClause σ o) = clause ans o
  | none => by simp only [AO.SvelteCore.AwaitClause]
  | some ⟨_, b, _, _⟩ => by simp only [AO.SvelteCore.AwaitClause, A.SvelteCore.AwaitClause, clause, nodes_m b]
theorem branches_m : ∀ o, branches ans (AL.SvelteCore.IfBranch σ o) = branches ans o
  | [] => by simp only [AL.SvelteCore.IfBranch]
  | ⟨_, b, _⟩ :: bs => by simp only [AL.SvelteCore.IfBranch, A.SvelteCore.IfBranch, branches, nodes_m b, branches_m bs]
theorem elem_m : ∀ e, elem ans (A.SvelteCore.Element σ e) = elem ans e
  | ⟨f, _, _, as, cs, _, _⟩ => by simp only [A.SvelteCore.Element, elem, nodes_m cs, attrs_m]
end
end

theorem nodes_map (ns : List SvelteCore.Node) (σ : Mv) (ans : String → GExpr) :
    nodes ans (ns.map (SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ)) = nodes ans ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons, nodes, node_m, ih]

/-! ## The analysis of a component -/

/-- **The styles of a component read from its source text** (sec-css-selector-analysis): the output of the
    command `css-full` for each of its style sheets. -/
def cssOf (scope : String) (ans : String → GExpr) (lits : List (String × JsPrim)) (c : Component) : List Lean.Json :=
  c.styles.map fun s =>
    cssFullRun { template := template ans c, sheet := sheetInput s.sheet, scope := some scope, literals := some lits }

/-- **The styles do not depend on the amount or kind of white space** (notation.tests.whitespace-insignificant):
    two components with the same fragment up to positions and the same style sheets up to positions and the white
    space of An+B expressions have the same early errors, used selectors, scoped elements, warnings, effective
    selectors and keyframes. -/
theorem css_same {σ₁ σ₂ : Mv} {ns : List SvelteCore.Node} {c₁ c₂ : Component}
    (h₁ : c₁.fragment = ns.map (SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ₁))
    (h₂ : c₂.fragment = ns.map (SvelteStatic.Pkg00Front16.A.SvelteCore.Node σ₂))
    (hs : c₁.styles.map (wSheet ·.sheet) = c₂.styles.map (wSheet ·.sheet))
    (scope : String) (ans : String → GExpr) (lits : List (String × JsPrim)) :
    cssOf scope ans lits c₁ = cssOf scope ans lits c₂ := by
  have ht : template ans c₁ = template ans c₂ := by
    unfold template; rw [h₁, h₂, nodes_map, nodes_map]
  have e : ∀ c : Component, cssOf scope ans lits c = (c.styles.map (wSheet ·.sheet)).map fun s =>
      cssFullRun { template := template ans c, sheet := sheetInput s, scope := some scope, literals := some lits } := by
    intro c; simp only [cssOf, List.map_map, Function.comp_def, sheetInput_w]
  rw [e, e, hs, ht]

end SvelteStyle.Pkg00Front16
