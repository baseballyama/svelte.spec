/-
  Annex D.5 (SvelteStatic): the early errors of style sheets (sec-style-early-errors-list) over
  the abstract syntax of style sheets of SvelteCore (sec-style-sheet-abstract-syntax). The
  syntax of CSS itself is an external standard: the style sheet is a parameter (the front end
  constructs it from the reference parser), never an axiom. See
  spec/93-annex-d-formal/05-static.md (sec-annex-d-static-codes).
-/
import SvelteStatic.CodesBase

namespace SvelteStatic

open SvelteCore

namespace Css

/-- Whether a simple selector is a bare `:global`, a `:global` pseudo-class without arguments
    (sec-global-blocks). -/
def isBareGlobal : CssSimpleSelector → Bool
  | .pseudoClass "global" none _ => true
  | _ => false

/-- Whether a simple selector is a `:global` pseudo-class, with or without arguments
    (sec-style-early-errors-global-function). -/
def isGlobalPseudo : CssSimpleSelector → Bool
  | .pseudoClass "global" _ _ => true
  | _ => false

/-- Whether a simple selector is a type selector, including `*` (css.global.selector-list,
    css.global.type-after). -/
def isType : CssSimpleSelector → Bool
  | .type .. => true
  | _ => false

/-- The span of a simple selector. -/
def simpleSpan : CssSimpleSelector → Span
  | .nesting sp | .type _ _ sp | .id _ sp | .class_ _ sp | .attribute _ _ _ _ sp
  | .pseudoClass _ _ sp | .pseudoElement _ _ sp | .nth _ sp | .percentage _ sp => sp

/-- Whether every complex selector of a selector list consists of exactly one relative selector
    (step 5 of sec-isunscopedpseudoclass). -/
def singleRelatives (l : CssSelectorList) : Bool := l.selectors.all (·.relatives.length == 1)

mutual

/-- IsUnscopedPseudoClass(s) (sec-isunscopedpseudoclass). -/
def isUnscopedPseudoClass : CssSimpleSelector → Bool
  | .pseudoClass name args _ =>
    match args with
    | none => true
    | some l =>
      if allGlobalList l then true
      else if name == "has" || name == "is" || name == "where" then false
      else if name == "not" then singleRelatives l
      else true
  | _ => false

/-- Whether every relative selector of every complex selector of a selector list satisfies
    IsGlobalRelativeSelector (step 3 of sec-isunscopedpseudoclass). -/
def allGlobalList : CssSelectorList → Bool
  | ⟨cs, _⟩ => allGlobalComplexes cs

/-- `allGlobalList` over a list of complex selectors. -/
def allGlobalComplexes : List CssComplexSelector → Bool
  | [] => true
  | ⟨rs, _⟩ :: cs => allGlobalRelatives rs && allGlobalComplexes cs

/-- Whether every relative selector of a list satisfies IsGlobalRelativeSelector. -/
def allGlobalRelatives : List CssRelativeSelector → Bool
  | [] => true
  | r :: rs => isGlobalRelative r && allGlobalRelatives rs

/-- IsGlobalRelativeSelector(r) (sec-isglobalrelativeselector). -/
def isGlobalRelative : CssRelativeSelector → Bool
  | ⟨_, ss, _⟩ =>
    match ss with
    | [] => false
    | s :: _ =>
      if !isGlobalPseudo s then false
      else if isBareGlobal s then true
      else allUnscopedOrElement ss

/-- Whether every simple selector of a list is a pseudo-element selector or satisfies
    IsUnscopedPseudoClass (step 4 of sec-isglobalrelativeselector). -/
def allUnscopedOrElement : List CssSimpleSelector → Bool
  | [] => true
  | s :: ss =>
    (match s with
     | .pseudoElement .. => true
     | _ => isUnscopedPseudoClass s) && allUnscopedOrElement ss

end


mutual

/-- The complex selectors of a selector list and of the arguments of its pseudo-class selectors,
    at any depth, each with whether it is in pseudo-class arguments; the arguments of
    pseudo-element selectors are not examined (sec-style-early-errors-list). -/
def complexesOf (inArgs : Bool) : CssSelectorList → List (CssComplexSelector × Bool)
  | ⟨cs, _⟩ => complexesOfList inArgs cs

/-- `complexesOf` over a list of complex selectors. -/
def complexesOfList (inArgs : Bool) : List CssComplexSelector → List (CssComplexSelector × Bool)
  | [] => []
  | ⟨rs, sp⟩ :: cs => ((⟨rs, sp⟩, inArgs) :: complexesOfRelatives rs) ++ complexesOfList inArgs cs

/-- The complex selectors in the pseudo-class arguments of a list of relative selectors. -/
def complexesOfRelatives : List CssRelativeSelector → List (CssComplexSelector × Bool)
  | [] => []
  | ⟨_, ss, _⟩ :: rs => complexesOfSimples ss ++ complexesOfRelatives rs

/-- The complex selectors in the pseudo-class arguments of a list of simple selectors. -/
def complexesOfSimples : List CssSimpleSelector → List (CssComplexSelector × Bool)
  | [] => []
  | .pseudoClass _ (some l) _ :: ss => complexesOf true l ++ complexesOfSimples ss
  | _ :: ss => complexesOfSimples ss

end

/-- The nesting selectors of a selector list, including those in pseudo-class arguments and not
    those in pseudo-element arguments (css.nesting.placement,
    css.global-block.nested-modifier-start), by their spans. -/
def nestingSpans (l : CssSelectorList) : List Span :=
  (complexesOf false l).flatMap (fun (c, _) => c.relatives.flatMap (fun r =>
    r.selectors.filterMap (fun | .nesting sp => some sp | _ => none)))

/-- Whether a relative selector starts a global block: its first simple selector is a bare
    `:global` (sec-global-blocks). -/
def startsGlobalBlock (r : CssRelativeSelector) : Bool := r.selectors.head?.any isBareGlobal

/-- Whether a complex selector is a lone `:global`: one relative selector consisting of a bare
    `:global` only (css.global-block.list). -/
def isLoneGlobal (c : CssComplexSelector) : Bool :=
  match c.relatives with
  | [r] => match r.selectors with
    | [s] => isBareGlobal s
    | _ => false
  | _ => false

/-- Whether a rule is a global block rule: some relative selector of its selector list starts a
    global block (sec-global-blocks). -/
def isGlobalBlockRule (l : CssSelectorList) : Bool :=
  l.selectors.any (fun c => c.relatives.any startsGlobalBlock)

/-- Whether a rule is a lone global block (`:global { ... }`, sec-global-blocks). -/
def isLoneGlobalBlock (l : CssSelectorList) : Bool :=
  match l.selectors with
  | [c] => isLoneGlobal c
  | _ => false

/-- The first relative selector of a complex selector that satisfies IsGlobalRelativeSelector,
    with its index (sec-style-early-errors-global-function). -/
def firstGlobal (c : CssComplexSelector) : Option (CssRelativeSelector × Nat) :=
  (c.relatives.zipIdx.find? (fun (r, _) => isGlobalRelative r))

/-- The early errors of a complex selector c, at the top level or in pseudo-class arguments
    (`inArgs`): css.global-block.placement (in pseudo-class arguments only), css.global.placement,
    css.global.selector-list, css.global.type-after and css.global.selector. -/
def complexDiags (c : CssComplexSelector) (inArgs : Bool) : List XDiagnostic :=
  let n := c.relatives.length
  let g := firstGlobal c
  (match g with
   | some (r, _) =>
     if inArgs && startsGlobalBlock r then [xdiag .css_global_block_invalid_placement r.span] else []
   | none => []) ++
  (match g with
   | some (r, i) =>
     let hasArgs := r.selectors.head?.any (fun | .pseudoClass _ (some _) _ => true | _ => false)
     if hasArgs && i != 0 && i + 1 != n && (c.relatives.drop (i + 1)).any (!isGlobalRelative ·)
     then [xdiag .css_global_invalid_placement r.span] else []
   | none => []) ++
  c.relatives.flatMap (fun r => r.selectors.zipIdx.flatMap (fun (s, i) =>
    if !isGlobalPseudo s then [] else
    let args := match s with | .pseudoClass _ a _ => a | _ => none
    (match args with
     | some l =>
       if i != 0 && ((l.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?)).any isType
       then [xdiag .css_global_invalid_selector_list (simpleSpan s)] else []
     | none => []) ++
    (if (r.selectors[i + 1]?).any isType then
      [xdiag .css_type_selector_invalid_placement (simpleSpan s)] else []) ++
    (match args with
     | some l =>
       if l.selectors.length > 1 && (n > 1 || r.selectors.length > 1) then
         [xdiag .css_global_invalid_selector (simpleSpan s)] else []
     | none => [])))

/-- The early errors of a rule with selector list `l` and block `block`; `hasParent` is whether
    the rule has a parent rule (through at-rules), and `parentLoneTop` whether its parent rule is
    a lone global block without a parent rule: css.global-block.modifier-start,
    css.global-block.modifier, css.global-block.combinator, css.global-block.list,
    css.global-block.list-mixed, css.global-block.declaration,
    css.global-block.nested-modifier-start, css.nesting.placement and
    css.selector.leading-combinator, and `complexDiags` for every complex selector of `l` and of
    its pseudo-class arguments. -/
def ruleDiags (hasParent parentLoneTop : Bool) (l : CssSelectorList) (block : List CssNode)
    (sp : Span) : List XDiagnostic :=
  let top := l.selectors
  let perRelative := top.flatMap (fun c => c.relatives.zipIdx.flatMap (fun (r, i) =>
    (if startsGlobalBlock r && r.selectors.length > 1 && i == 0 && !hasParent then
      [xdiag .css_global_block_invalid_modifier_start r.span] else []) ++
    (match r.selectors.zipIdx.find? (fun (s, _) => isBareGlobal s) with
     | some (_, k) => if k != 0 then [xdiag .css_global_block_invalid_modifier r.span] else []
     | none => []) ++
    (if startsGlobalBlock r && (r.combinator.any (· != .descendant)) then
      [xdiag .css_global_block_invalid_combinator r.span] else []) ++
    (if isLoneGlobal c && top.length > 1 then [xdiag .css_global_block_invalid_list r.span] else [])))
  let mixed := if isGlobalBlockRule l && top.any (fun c => !c.relatives.any startsGlobalBlock) then
      [xdiag .css_global_block_invalid_list l.span] else []
  let decl := if isLoneGlobalBlock l && block.any (fun | .declaration _ => true | _ => false) then
      [xdiag .css_global_block_invalid_declaration sp] else []
  let nestedStart := if parentLoneTop then
      (nestingSpans l).map (xdiag .css_global_block_invalid_modifier_start) else []
  let exempt : Option Span := match top with
    | [c] => match c.relatives.head? with
      | some r => match r.selectors with
        | [.pseudoClass "global" (some a) _] =>
          match (a.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?) with
          | some (.nesting nsp) => some nsp
          | _ => none
        | _ => none
      | none => none
    | _ => none
  let nesting := if hasParent then [] else
      ((nestingSpans l).filter (fun nsp => exempt != some nsp)).map
        (xdiag .css_nesting_selector_invalid_placement)
  let leading := if hasParent then [] else
      top.filterMap (fun c => match c.relatives.head? with
        | some r => if r.combinator.isSome then some (xdiag .css_selector_invalid r.span) else none
        | none => none)
  perRelative ++ mixed ++ decl ++ nestedStart ++ nesting ++ leading ++
    (complexesOf false l).flatMap (fun (c, inArgs) => complexDiags c inArgs)

mutual

/-- The early errors of the rules of a list of items of a style sheet or block
    (sec-style-early-errors-list); `hasParent` and `parentLoneTop` describe the enclosing rule. -/
def nodesDiags (hasParent parentLoneTop : Bool) : List CssNode → List XDiagnostic
  | [] => []
  | n :: ns => nodeDiags hasParent parentLoneTop n ++ nodesDiags hasParent parentLoneTop ns

/-- The early errors of one item: a rule (and the rules of its block, whose parent rule it is);
    an at-rule (the rules of its block keep the enclosing parent rule, NOTE of
    css.nesting.placement); a declaration has none. -/
def nodeDiags (hasParent parentLoneTop : Bool) : CssNode → List XDiagnostic
  | .rule ⟨l, block, sp⟩ =>
    ruleDiags hasParent parentLoneTop l block sp ++
      nodesDiags true (isLoneGlobalBlock l && !hasParent) block
  | .atRule ⟨_, _, some block, _⟩ => nodesDiags hasParent parentLoneTop block
  | .atRule ⟨_, _, none, _⟩ => []
  | .declaration _ => []

end

/-- The early errors of a style sheet (sec-style-early-errors-list). -/
def sheetDiags (s : StyleSheet) : List XDiagnostic := nodesDiags false false s.children

end Css

end SvelteStatic
