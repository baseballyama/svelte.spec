/-
  Annex D.4 (SvelteSyntax): the construction of the abstract syntax of a style sheet
  (`SvelteCore.StyleSheet`, sec-style-sheet-abstract-syntax) from the parse tree of `Css`
  (sec-style-sheet-syntax), and its theorems.

  The grammar of sec-style-sheet-syntax is part of the grammar of the specification, so the style
  sheet of a top-level `style` element has a parse tree like the rest of the component. The
  syntax of CSS itself (CSS Syntax Module Level 3, the values of properties, the meaning of
  at-rules) is not modelled: values and preludes stay text, and the names of selectors are the
  values of their identifiers (sec-style-sheet-syntax-identifiers).

  As in `SvelteSyntax/Build.lean`, a child that a production always produces is taken with a proof
  that it is there (`cssReqs`), and `cssReqs_sound` checks in the kernel that the grammar
  produces it, so that the construction is total on the parse trees of the grammar. See
  spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-abstract-syntax).
-/
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Full

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

/-! ## Requirements -/

/-- The alternatives of `CssSimpleSelector` (sec-style-sheet-syntax-selectors). -/
def simpleAlts : List Label :=
  [.nt NT.CssNestingSelector, .nt NT.CssUniversalSelector, .nt NT.CssTypeSelector,
   .nt NT.CssIdSelector, .nt NT.CssClassSelector, .nt NT.CssPseudoElementSelector,
   .nt NT.CssPseudoClassSelector, .nt NT.CssAttributeSelector, .nt NT.CssPercentage]

/-- The items of a block: an at-rule, a nested rule or a declaration (sec-style-sheet-syntax-rules). -/
def blockItemAlts : List Label := [.nt NT.CssAtRule, .nt NT.CssRule, .nt NT.CssDeclaration]

/-- The required children of the nonterminals of sec-style-sheet-syntax: the parts that
    sec-style-sheet-abstract-syntax names and that every match produces. -/
def cssReqs (n : Nat) : List (List Label) :=
  if n = NT.CssTopLevelItem then [[.nt NT.CssAtRule, .nt NT.CssRule]]
  else if n = NT.CssAtRule then [[.nt NT.CssIdentifier], [.nt NT.CssValue]]
  else if n = NT.CssRule then [[.nt NT.CssSelectorList], [.nt NT.CssBlock]]
  else if n = NT.CssBlockItem then [blockItemAlts]
  else if n = NT.CssDeclaration then [[.nt NT.CssDeclarationProperty], [.nt NT.CssValue]]
  else if n = NT.CssSelectorList then [[.nt NT.CssComplexSelector]]
  else if n = NT.CssPseudoArguments then [[.nt NT.CssPseudoComplexSelector]]
  else if n = NT.CssComplexSelector then [[.nt NT.CssCompoundSelector]]
  else if n = NT.CssPseudoComplexSelector then [[.nt NT.CssPseudoCompoundSelector]]
  else if n = NT.CssCompoundSelector then [[.nt NT.CssSimpleSelector]]
  else if n = NT.CssPseudoCompoundSelector then [[.nt NT.CssNth, .nt NT.CssSimpleSelector]]
  else if n = NT.CssSimpleSelector then [simpleAlts]
  else if n = NT.CssTypeSelector || n = NT.CssIdSelector || n = NT.CssClassSelector ||
      n = NT.CssPseudoElementSelector || n = NT.CssPseudoClassSelector ||
      n = NT.CssAttributeSelector then [[.nt NT.CssIdentifier]]
  else if n = NT.CssUniversalSelector then [[.nt NT.CssTypeSelectorNamespace]]
  else []

/-- The check of `cssReqs` against the grammar (sec-grammar-notation-abstract-syntax). -/
def checkCssReqs : Bool :=
  (List.range grammar.rules.size).all fun n =>
    (cssReqs n).all fun ls => mustHave grammar ls (grammar.rules[n]?.getD .any)

/-- The requirements of the style sheet construction hold for the grammar of the specification,
    evaluated by the kernel (sec-style-sheet-syntax, sec-grammar-notation-abstract-syntax). -/
theorem cssReqs_check : checkCssReqs = true := by decide +kernel

/-- **The requirements of the style sheet construction are sound** (sec-style-sheet-syntax). -/
theorem cssReqs_sound : ReqsSound grammar cssReqs := by
  intro n b hb ls hls
  have hn : n < grammar.rules.size := by
    rcases Nat.lt_or_ge n grammar.rules.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hb
  have := cssReqs_check
  simp only [checkCssReqs, List.all_eq_true, List.mem_range] at this
  have := this n hn ls hls
  simpa [hb] using this

/-- A tree complete for `cssReqs` (sec-style-sheet-abstract-syntax). -/
abbrev OkC (t : PNode) : Prop := complete cssReqs t = true

/-- The children of a complete node are complete (sec-grammar-notation-goal). -/
theorem child_okC {n i j : Nat} {cs : Forest} {c : PNode} (h : OkC (.node n i j cs)) (hm : c ∈ cs) :
    OkC c := by
  simp only [OkC, complete, Bool.and_eq_true] at h
  exact completeL_mem h.2 c hm

/-- A complete node has a child for each of its requirements (sec-style-sheet-abstract-syntax). -/
theorem reqC_has {n i j : Nat} {cs : Forest} {ls : List Label} (h : OkC (.node n i j cs))
    (hr : ls ∈ cssReqs n) : hasLabel ls cs = true := by
  simp only [OkC, complete, reqsOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 ls hr

/-- The required child labelled in `ls` of a complete node (sec-style-sheet-abstract-syntax). -/
def needC {n i j : Nat} {cs : Forest} (h : OkC (.node n i j cs)) (ls : List Label)
    (hr : ls ∈ cssReqs n) : {c : PNode // c ∈ cs ∧ ls.contains c.label = true} :=
  pick ls cs (reqC_has h hr)

/-! ## Identifiers -/

/-- Whether a code point is an ASCII hexadecimal digit (sec-style-sheet-syntax-identifiers). -/
def isHexDigit (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)

/-- The value of a hexadecimal digit (sec-style-sheet-syntax-identifiers). -/
def hexDigitValue (c : Nat) : Nat :=
  if c ≤ 57 then c - 48 else if c ≤ 70 then c - 55 else c - 87

/-- The white space that may follow a hexadecimal escape (`CssIdentifierEscape`,
    sec-style-sheet-syntax-identifiers), other than CR LF. -/
def isEscapeWs (c : Nat) : Bool :=
  [9, 10, 11, 12, 13, 32, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF].contains c ||
    (0x2000 ≤ c && c ≤ 0x200A)

/-- Up to six hexadecimal digits at the start of a list, and the rest (sec-style-sheet-syntax-identifiers). -/
def takeHex : Nat → List Nat → List Nat × List Nat
  | 0, l => ([], l)
  | _, [] => ([], [])
  | n + 1, c :: l =>
    if isHexDigit c then let (h, r) := takeHex n l; (c :: h, r) else ([], c :: l)

/-- The code point that a hexadecimal escape denotes, with U+FFFD for zero, a surrogate or a value
    above U+10FFFF ([CSS Syntax, consume an escaped code point], sec-style-sheet-syntax-identifiers). -/
def hexEscapeValue (ds : List Nat) : Nat :=
  let v := ds.foldl (fun a c => 16 * a + hexDigitValue c) 0
  if v = 0 || (0xD800 ≤ v && v ≤ 0xDFFF) || v > 0x10FFFF then 0xFFFD else v

/-- `takeHex` takes a part of the list (sec-style-sheet-syntax-identifiers). -/
theorem takeHex_length (n : Nat) (l : List Nat) :
    (takeHex n l).1.length + (takeHex n l).2.length = l.length := by
  induction n generalizing l with
  | zero => simp [takeHex]
  | succ n ih =>
    cases l with
    | nil => simp [takeHex]
    | cons c l =>
      simp only [takeHex]
      split
      · simp only [List.length_cons]; have := ih l; omega
      · simp

/-- The value of an identifier with a bound `n` on the number of steps
    (sec-style-sheet-syntax-identifiers); `identValue` gives the length of the text, which
    suffices, since each step consumes at least one code point. -/
def identValueF : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, 92 :: l =>
    match l with
    | [] => [92]
    | c :: l' =>
      if isHexDigit c then
        let hs := takeHex 6 l
        let rest := match hs.2 with
          | 13 :: 10 :: r => r
          | d :: r => if isEscapeWs d then r else d :: r
          | [] => []
        hexEscapeValue hs.1 :: identValueF n rest
      else c :: identValueF n l'
  | n + 1, c :: l => c :: identValueF n l

/-- The **value of an identifier** (sec-style-sheet-syntax-identifiers): each hexadecimal escape (a
    `\` followed by one to six hexadecimal digits and an optional single white space or CR LF) is
    replaced by the code point it denotes (`hexEscapeValue`), and any other escape by the code
    point after the `\`. -/
def identValue (l : List Nat) : List Nat := identValueF l.length l

/-- **An identifier without escapes is its own value** (sec-style-sheet-syntax-identifiers). -/
theorem identValueF_noEscape : ∀ (n : Nat) (l : List Nat), 92 ∉ l → identValueF n l = l := by
  intro n
  induction n with
  | zero => intro l _; rfl
  | succ n ih =>
    intro l h
    cases l with
    | nil => rfl
    | cons c l =>
      have hc : c ≠ 92 := fun e => h (e ▸ List.mem_cons_self ..)
      have hl : 92 ∉ l := fun m => h (List.mem_cons_of_mem _ m)
      rw [identValueF.eq_def]
      split <;> simp_all

/-- **An identifier without escapes is its own value** (sec-style-sheet-syntax-identifiers). -/
theorem identValue_noEscape (l : List Nat) (h : 92 ∉ l) : identValue l = l :=
  identValueF_noEscape _ l h

/-- **An escape that is not hexadecimal denotes the code point after the `\`**
    (sec-style-sheet-syntax-identifiers). -/
theorem identValueF_simpleEscape (n c : Nat) (l : List Nat) (h : isHexDigit c = false) :
    identValueF (n + 1) (92 :: c :: l) = c :: identValueF n l := by
  simp [identValueF, h]

/-- **Hexadecimal escapes** (sec-style-sheet-syntax-identifiers): `\41 b` is `Ab` (the white space
    after the escape is part of it); `\0`, `\D800` and `\110000` denote U+FFFD, as CSS Syntax
    requires, where the reference implementation keeps zero and the surrogate and fails on the
    value above U+10FFFF (the NOTE of sec-style-sheet-syntax-identifiers). -/
theorem identValue_hex :
    identValue [92, 52, 49, 32, 98] = [0x41, 98] ∧
    identValue [92, 48] = [0xFFFD] ∧
    identValue [92, 68, 56, 48, 48] = [0xFFFD] ∧
    identValue [92, 49, 49, 48, 48, 48, 48] = [0xFFFD] := by
  decide

/-! ## Combinators and relative selectors -/

/-- An item of a complex selector, in source order: a combinator (`none` for none) or a compound
    selector with its span (sec-style-sheet-syntax-selectors). -/
inductive ComplexItem where
  | comb (c : CssCombinator)
  | compound (sels : List CssSimpleSelector) (span : Span)

/-- The relative selectors of a complex selector (sec-style-sheet-abstract-syntax): each compound
    selector with the combinator before it: none for the first compound selector unless explicit
    combinators precede it, and otherwise the last of the combinators since the previous compound
    selector. `pending` is that combinator so far. -/
def assemble (pending : Option CssCombinator) : List ComplexItem → List CssRelativeSelector
  | [] => []
  | .comb c :: rest => assemble (some c) rest
  | .compound sels sp :: rest =>
    { combinator := pending, selectors := sels, span := sp } :: assemble none rest

/-- Whether an item is a compound selector (sec-style-sheet-syntax-selectors). -/
def ComplexItem.isCompound : ComplexItem → Bool
  | .compound _ _ => true
  | .comb _ => false

/-- **A complex selector has a relative selector for each compound selector**
    (sec-style-sheet-abstract-syntax). -/
theorem assemble_length (pending : Option CssCombinator) (items : List ComplexItem) :
    (assemble pending items).length = (items.filter ComplexItem.isCompound).length := by
  induction items generalizing pending with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | comb c => simp [assemble, ih, ComplexItem.isCompound]
    | compound s sp => simp [assemble, ih, ComplexItem.isCompound, List.filter_cons]

/-- **The first relative selector has no combinator** unless explicit combinators precede it
    (sec-style-sheet-abstract-syntax). -/
theorem assemble_first (sels : List CssSimpleSelector) (sp : Span) (rest : List ComplexItem) :
    (assemble none (.compound sels sp :: rest)).head?.map (·.combinator) = some none := rfl

/-- **The last of several explicit combinators** is the combinator of the following relative
    selector (sec-style-sheet-abstract-syntax): for `a > + b`, the second relative selector has
    the combinator `+`. -/
theorem assemble_last_combinator (p : Option CssCombinator) (cs : List CssCombinator) (c : CssCombinator)
    (sels : List CssSimpleSelector) (sp : Span) (rest : List ComplexItem) :
    (assemble p ((cs ++ [c]).map ComplexItem.comb ++ .compound sels sp :: rest)).head?.map
      (·.combinator) = some (some c) := by
  induction cs generalizing p with
  | nil => rfl
  | cons d cs ih => exact ih (some d)

/-- The combinator of a `CssCombinatorSymbol` text (sec-style-sheet-syntax-selectors). -/
def combOfText (s : String) : CssCombinator :=
  if s == ">" then .child else if s == "+" then .nextSibling else if s == "~" then .subsequentSibling
  else .column

/-! ## The construction -/

section
variable (C : Ctx)

/-- The value of an identifier node, as a string (sec-style-sheet-syntax-identifiers). -/
def identOfC (t : PNode) : String := cpsToString (identValue (C.cps t.start t.stop))

/-- Whether a list of code points is white space only (sec-white-space). -/
def trimWs (l : List Nat) : List Nat :=
  ((l.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- The text of the `CssValueItem` nodes `items` that are not comments, without leading and
    trailing white space (sec-style-sheet-syntax-values: "Comments outside strings and URLs are not
    part of the value"; sec-style-sheet-abstract-syntax). -/
def valueOf (items : List PNode) : String :=
  let parts := items.filter fun t => !(t.children.any fun c => c.label == .nt NT.CssComment)
  cpsToString (trimWs (parts.flatMap fun t => C.cps t.start t.stop))

/-- The `CssValueItem` children of a `CssValue` node (sec-style-sheet-syntax-values). -/
def valueItems (t : PNode) : List PNode :=
  t.children.filter fun c => c.label == .nt NT.CssValueItem

/-- The matcher of an attribute selector (`CssAttributeSelectorMatcher`, sec-style-sheet-syntax-selectors). -/
def matcherOf (s : String) : CssAttributeMatcher :=
  if s == "~=" then .includes else if s == "|=" then .dashMatch else if s == "^=" then .prefixMatch
  else if s == "$=" then .suffixMatch else if s == "*=" then .substringMatch else .equals

/-- The ASCII letters from `a` (the flags of an attribute selector, sec-style-sheet-syntax-selectors). -/
def lettersFromC (a : Nat) : List Nat :=
  ((C.cps a C.S.size).takeWhile fun c => (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122))

/-- An attribute selector (sec-style-sheet-abstract-syntax): its name, matcher, value (the text
    between the quotes, or the unquoted text) and flags. -/
def attributeOf (t : PNode) (h : OkC t) : CssSimpleSelector :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.CssAttributeSelector then
      let nm := needC h [.nt NT.CssIdentifier] (by subst hn; decide)
      let m := pick? [.nt NT.CssAttributeSelectorMatcher] cs
      let v := pick? [.nt NT.CssAttributeSelectorValue] cs
      let value := v.map fun v =>
        let a := v.1.start
        let b := v.1.stop
        if C.at? a == some 34 || C.at? a == some 39 then C.str (a + 1) (b - 1) else C.str a b
      let afterValue := (v.map (·.1.stop)).getD nm.1.stop
      let flags := cpsToString (lettersFromC C (C.skipWs afterValue))
      .attribute (identOfC C nm.1) (m.map fun m => matcherOf (C.textOf m.1)) value flags ⟨i, j⟩
    else .attribute "" none none "" ⟨i, j⟩
  | .ext _ i j, _ => .attribute "" none none "" ⟨i, j⟩

/-- A type or universal selector (sec-style-sheet-abstract-syntax): its name, `*` for the
    universal selector, and its namespace prefix: for `ns|name`, the namespace is `ns` and the
    name is `name` (or `*`). -/
def typeOf (t : PNode) (h : OkC t) : CssSimpleSelector :=
  match t, h with
  | .node n i j cs, h =>
    let first : String :=
      if hn : n = NT.CssTypeSelector then identOfC C (needC h [.nt NT.CssIdentifier] (by subst hn; decide)).1
      else "*"
    match pick? [.nt NT.CssTypeSelectorNamespace] cs with
    | some ns =>
      if C.at? ns.1.start == some 124 then
        let second := match pick? [.nt NT.CssIdentifier] ns.1.children with
          | some id => identOfC C id.1
          | none => "*"
        .type second (some first) ⟨i, j⟩
      else .type first none ⟨i, j⟩
    | none => .type first none ⟨i, j⟩
  | .ext _ i j, _ => .type "*" none ⟨i, j⟩

/-- The combinator of a `CssCombinator` or `CssPseudoCombinator` node: the last of its explicit
    combinators, or the descendant combinator if there is none (sec-style-sheet-abstract-syntax). -/
def combinatorOf (t : PNode) : CssCombinator :=
  match (t.children.filter fun c => c.label == .nt NT.CssCombinatorSymbol).getLast? with
  | some s => combOfText (C.textOf s)
  | none => .descendant

/-- The span of a compound selector (sec-style-sheet-syntax-selectors): up to the end of its last
    selector; the `of` after an An+B expression, and the white space after it, are not part of it. -/
def compoundSpan (t : PNode) : Span :=
  ⟨t.start, match t.children.getLast? with
    | some c => match pick? [.nt NT.CssNthEnd] c.children with
      | some e => e.1.start
      | none => c.stop
    | none => t.stop⟩

/-- The end of a selector list (sec-style-sheet-syntax-selectors): the end of its last complex
    selector; the white space and comments before the `{` are not part of it. The arguments of a
    pseudo-class or pseudo-element end with their `)`. -/
def listStop (j : Nat) (cs : Forest) : Nat :=
  match (picks [.nt NT.CssComplexSelector] cs).getLast? with
  | some c => c.1.stop
  | none => j

mutual

/-- A selector list: the complex selectors of a `CssSelectorList` or `CssPseudoArguments` node
    (sec-style-sheet-abstract-syntax). -/
def selectorListOf (t : PNode) (h : OkC t) : CssSelectorList :=
  match t, h with
  | .node n i j cs, h =>
    let items := (picks [.nt NT.CssComplexSelector, .nt NT.CssPseudoComplexSelector] cs).attach.map
      fun ⟨c, _⟩ =>
        have := size_child (n := n) (i := i) (j := j) c.2.1
        complexOf c.1 (child_okC h c.2.1)
    { selectors := items, span := ⟨i, listStop j cs⟩ }
  | .ext _ i j, _ => { selectors := [], span := ⟨i, j⟩ }
termination_by 5 * sizeOf t + 4
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A complex selector: its relative selectors (sec-style-sheet-abstract-syntax), assembled from
    its combinators and compound selectors in source order (`assemble`). -/
def complexOf (t : PNode) (h : OkC t) : CssComplexSelector :=
  match t, h with
  | .node n i j cs, h =>
    let items := (picks [.nt NT.CssCombinatorSymbol, .nt NT.CssCombinator, .nt NT.CssPseudoCombinator,
        .nt NT.CssCompoundSelector, .nt NT.CssPseudoCompoundSelector] cs).attach.map fun ⟨c, _⟩ =>
      have := size_child (n := n) (i := i) (j := j) c.2.1
      if c.1.label == .nt NT.CssCombinatorSymbol then ComplexItem.comb (combOfText (C.textOf c.1))
      else if c.1.label == .nt NT.CssCombinator || c.1.label == .nt NT.CssPseudoCombinator then
        ComplexItem.comb (combinatorOf C c.1)
      else ComplexItem.compound (compoundOf c.1 (child_okC h c.2.1)) (compoundSpan c.1)
    { relatives := assemble none items, span := ⟨i, j⟩ }
  | .ext _ i j, _ => { relatives := [], span := ⟨i, j⟩ }
termination_by 5 * sizeOf t + 3
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A compound selector: its simple selectors and An+B expressions (sec-style-sheet-abstract-syntax). -/
def compoundOf (t : PNode) (h : OkC t) : List CssSimpleSelector :=
  match t, h with
  | .node n i j cs, h =>
    (picks [.nt NT.CssSimpleSelector, .nt NT.CssNth] cs).attach.map fun ⟨c, _⟩ =>
      have := size_child (n := n) (i := i) (j := j) c.2.1
      if c.1.label == .nt NT.CssNth then .nth (C.textOf c.1) (spanOf c.1)
      else simpleOf c.1 (child_okC h c.2.1)
  | .ext _ _ _, _ => []
termination_by 5 * sizeOf t + 2
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A simple selector, from a `CssSimpleSelector` node (sec-style-sheet-abstract-syntax). -/
def simpleOf (t : PNode) (h : OkC t) : CssSimpleSelector :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.CssSimpleSelector then
      let ⟨c, hm, _⟩ := needC h simpleAlts (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hm
      simpleAltOf c (child_okC h hm)
    else .nesting ⟨i, j⟩
  | .ext _ i j, _ => .nesting ⟨i, j⟩
termination_by 5 * sizeOf t + 1
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A simple selector, from the alternative of `CssSimpleSelector` that matched
    (sec-style-sheet-abstract-syntax). -/
def simpleAltOf (t : PNode) (h : OkC t) : CssSimpleSelector :=
  match t, h with
  | .node k a b ccs, hc =>
    if k = NT.CssNestingSelector then .nesting ⟨a, b⟩
    else if k = NT.CssUniversalSelector || k = NT.CssTypeSelector then typeOf C (.node k a b ccs) hc
    else if k = NT.CssAttributeSelector then attributeOf C (.node k a b ccs) hc
    else if k = NT.CssPercentage then .percentage (C.str a b) ⟨a, b⟩
    else if hk : k = NT.CssIdSelector ∨ k = NT.CssClassSelector ∨ k = NT.CssPseudoElementSelector ∨
        k = NT.CssPseudoClassSelector then
      let nm := needC hc [.nt NT.CssIdentifier] (by
        rcases hk with h | h | h | h <;> (subst h; decide))
      let name := identOfC C nm.1
      if k = NT.CssIdSelector then .id name ⟨a, b⟩
      else if k = NT.CssClassSelector then .class_ name ⟨a, b⟩
      else
        let args := match pick? [.nt NT.CssPseudoArguments] ccs with
          | some ⟨p, hpm, _⟩ =>
            have := size_child (n := k) (i := a) (j := b) hpm
            some (selectorListOf p (child_okC hc hpm))
          | none => none
        if k = NT.CssPseudoElementSelector then .pseudoElement name args ⟨a, b⟩
        else .pseudoClass name args ⟨a, b⟩
    else .nesting ⟨a, b⟩
  | .ext _ a b, _ => .nesting ⟨a, b⟩
termination_by 5 * sizeOf t
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

end

/-- A declaration (sec-style-sheet-syntax-rules, sec-style-sheet-abstract-syntax): its property,
    the text up to the first white space or `:` (with the `--` of a custom property), and its
    value, without comments and without leading and trailing white space. -/
def declarationOf (t : PNode) (h : OkC t) : CssDeclaration :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.CssDeclaration then
      let p := needC h [.nt NT.CssDeclarationProperty] (by subst hn; decide)
      let v := needC h [.nt NT.CssValue] (by subst hn; decide)
      let first := (cs.filter fun c => c.label == .nt NT.CssValueItem)
      { property := C.str i p.1.stop, value := valueOf C (first ++ valueItems v.1), span := ⟨i, j⟩ }
    else { property := "", value := "", span := ⟨i, j⟩ }
  | .ext _ i j, _ => { property := "", value := "", span := ⟨i, j⟩ }

mutual

/-- The items of a block (`CssBlock`): its declarations, nested rules and at-rules in source order
    (sec-style-sheet-abstract-syntax). -/
def blockOf (t : PNode) (h : OkC t) : List CssNode :=
  match t, h with
  | .node n i j cs, h =>
    (picks [.nt NT.CssBlockItem] cs).attach.map fun ⟨c, _⟩ =>
      have := size_child (n := n) (i := i) (j := j) c.2.1
      blockItemOf c.1 (child_okC h c.2.1)
  | .ext _ _ _, _ => []
termination_by 3 * sizeOf t + 2
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- An item of a block, from a `CssBlockItem` node: the at-rule, rule or declaration it matched
    (sec-style-sheet-syntax-rules). -/
def blockItemOf (t : PNode) (h : OkC t) : CssNode :=
  match t, h with
  | .node k a b ccs, hc =>
    if hk : k = NT.CssBlockItem then
      let ⟨x, hxm, _⟩ := needC hc blockItemAlts (by subst hk; decide)
      have := size_child (n := k) (i := a) (j := b) hxm
      itemOf x (child_okC hc hxm)
    else .declaration { property := "", value := "", span := ⟨a, b⟩ }
  | .ext _ a b, _ => .declaration { property := "", value := "", span := ⟨a, b⟩ }
termination_by 3 * sizeOf t + 1
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A rule, an at-rule or a declaration (sec-style-sheet-abstract-syntax): an at-rule has its name
    (the value of its identifier), its prelude (its value, without comments and leading and trailing
    white space) and its optional block; a rule its selector list and its block. -/
def itemOf (t : PNode) (h : OkC t) : CssNode :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.CssRule then
      let sl := needC h [.nt NT.CssSelectorList] (by subst hn; decide)
      let ⟨bl, hbm, _⟩ := needC h [.nt NT.CssBlock] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hbm
      .rule { prelude := selectorListOf C sl.1 (child_okC h sl.2.1),
              block := blockOf bl (child_okC h hbm), span := ⟨i, j⟩ }
    else if hn : n = NT.CssAtRule then
      let nm := needC h [.nt NT.CssIdentifier] (by subst hn; decide)
      let v := needC h [.nt NT.CssValue] (by subst hn; decide)
      let block := match pick? [.nt NT.CssBlock] cs with
        | some ⟨b, hbm, _⟩ =>
          have := size_child (n := n) (i := i) (j := j) hbm
          some (blockOf b (child_okC h hbm))
        | none => none
      .atRule { name := identOfC C nm.1, prelude := valueOf C (valueItems v.1), block, span := ⟨i, j⟩ }
    else .declaration (declarationOf C (.node n i j cs) h)
  | .ext _ i j, _ => .declaration { property := "", value := "", span := ⟨i, j⟩ }
termination_by 3 * sizeOf t
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

end

/-- **The style sheet** of a `Css` node (sec-style-sheet-abstract-syntax): its top-level rules and
    at-rules in source order. -/
def sheetOf (t : PNode) (h : OkC t) : StyleSheet :=
  match t, h with
  | .node n i j cs, h =>
    let children := (picks [.nt NT.CssTopLevelItem] cs).attach.filterMap fun ⟨c, _⟩ =>
      match c.1, child_okC h c.2.1 with
      | .node k a b ccs, hc =>
        if hk : k = NT.CssTopLevelItem then
          let x := needC hc [.nt NT.CssAtRule, .nt NT.CssRule] (by subst hk; decide)
          some (itemOf C x.1 (child_okC hc x.2.1))
        else none
      | .ext _ _ _, _ => none
    { children, span := ⟨i, j⟩ }
  | .ext _ i j, _ => { children := [], span := ⟨i, j⟩ }

/-- The style sheets of the top-level `style` elements of a `Component` node, in source order
    (sec-style-element, sec-style-sheet-abstract-syntax): the sheet of the `Css` child of each, or
    an empty sheet if the tree is not complete (which does not happen on the parse trees of the
    grammar, `parseForest_cssComplete`). -/
def sheetsOf (t : PNode) : List StyleSheet :=
  (picks [.nt NT.StyleElement] t.children).map fun s =>
    match pick? [.nt NT.Css] s.1.children with
    | some css =>
      if h : complete cssReqs css.1 = true then sheetOf C css.1 h
      else { children := [], span := spanOf css.1 }
    | none => { children := [], span := spanOf s.1 }

end

/-- **The abstract syntax of a component with its style sheets** (sec-grammar-notation-goal,
    sec-style-sheet-abstract-syntax): `Build.construct`, in which the sheet of each top-level
    `style` element is the style sheet constructed from its parse tree (`sheetsOf`). -/
def constructFull (C : Ctx) (X : Ext) : Option Component :=
  match parseForest C.S X with
  | some ts =>
    (build C ts).map fun c =>
      let sheets := match ts with
        | [t] => sheetsOf C t
        | _ => []
      { c with styles := (c.styles.zip sheets).map fun (s, sh) => { s with sheet := sh } }
  | none => none

/-- **The construction with style sheets succeeds exactly on the accepted source texts**
    (sec-grammar-notation-goal, notation.grammar.whole-input): for every answer of the external
    nonterminals that respects sec-external-nonterminals-conventions. -/
theorem constructFull_iff (C : Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X) :
    (constructFull C X).isSome ↔ ∃ Γ, Match grammar C.S X (.ref goal) 0 [] (some (C.S.size, Γ)) := by
  rw [← construct_iff C X hX]
  unfold constructFull construct
  cases parseForest C.S X with
  | none => rfl
  | some ts => simp

/-- **Only the style sheets are added** (sec-style-sheet-abstract-syntax): the abstract syntax of
    `constructFull` is that of `Build.construct` except for the `sheet` of each top-level `style`
    element. -/
theorem constructFull_same (C : Ctx) (X : Ext) (c : Component) (h : constructFull C X = some c) :
    ∃ c₀, construct C X = some c₀ ∧ c.source = c₀.source ∧ c.scripts = c₀.scripts ∧
      c.options = c₀.options ∧ c.fragment = c₀.fragment ∧
      c.styles.map (fun s => (s.span, s.attributes, s.content)) =
        (c₀.styles.take c.styles.length).map (fun s => (s.span, s.attributes, s.content)) := by
  unfold constructFull at h
  unfold construct
  cases hp : parseForest C.S X with
  | none => rw [hp] at h; simp at h
  | some ts =>
    rw [hp] at h
    simp only [Option.bind_some]
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨c₀, hc₀, rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.map_map, List.length_map, List.length_zip]
    generalize (match ts with | [t] => sheetsOf C t | _ => []) = sh
    induction c₀.styles generalizing sh with
    | nil => simp
    | cons s ss ih =>
      cases sh with
      | nil => simp
      | cons x xs =>
        simp only [List.zip_cons_cons, List.map_cons, List.length_cons, Function.comp_apply]
        rw [show min (ss.length + 1) (xs.length + 1) = min ss.length xs.length + 1 by omega]
        simp only [List.take_succ_cons, List.map_cons, ih xs]

/-- **Every parse tree of the style sheet is complete** (sec-style-sheet-syntax): the parse forest
    of an accepted source text satisfies `cssReqs` at every node. With `constructFull_sheets`,
    `sheetsOf` therefore constructs every style sheet from its parse tree. -/
theorem parseForest_cssComplete (S : Array Nat) (X : Ext) {ts : Forest} (h : parseForest S X = some ts) :
    completeL cssReqs ts = true := by
  obtain ⟨Γ, hI⟩ := forestOf_some (len := S.size) h
  exact MatchT.complete cssReqs_sound (interp_sound hI) rfl

/-- The children that `picks` takes are the children labelled in `ls`, in source order
    (sec-grammar-notation-abstract-syntax). -/
theorem picks_val (ls : List Label) (cs : Forest) :
    (picks ls cs).map (·.1) = cs.filter (fun c => ls.contains c.label) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [picks]
    split
    · rename_i hc
      simp only [List.map_cons, List.map_map, List.filter_cons, hc, ite_true]
      exact congrArg _ ih
    · rename_i hc
      simp only [List.map_map, List.filter_cons, Bool.not_eq_true] at hc ⊢
      simp only [hc, Bool.false_eq_true, ite_false]
      exact ih

/-- `pick?` finds a child when one is labelled in `ls` (sec-grammar-notation-abstract-syntax). -/
theorem pick?_isSome (ls : List Label) (cs : Forest) (h : hasLabel ls cs = true) :
    (pick? ls cs).isSome := by
  induction cs with
  | nil => simp [hasLabel] at h
  | cons c cs ih =>
    simp only [pick?]
    split
    · rfl
    · rename_i hc
      have : hasLabel ls cs = true := by
        simp only [hasLabel, List.any_cons, Bool.or_eq_true] at h
        exact h.resolve_left hc
      simpa using ih this

/-- Counting the items that a filter keeps (sec-style-element: the styles of a component are its
    top-level `style` elements). -/
theorem length_filterMap_ite {α β : Type} (l : List α) (P : α → Bool) (g : α → β) :
    (l.filterMap fun a => if P a then some (g a) else none).length = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases P a <;> simp [ih]

/-- **One style sheet per top-level `style` element** (sec-style-element,
    sec-style-sheet-abstract-syntax): `sheetsOf` gives as many sheets as `Build.component` gives
    styles. -/
theorem sheetsOf_length (C : Ctx) (t : PNode) (h : Ok t) :
    (sheetsOf C t).length = (component C t h).styles.length := by
  match t, h with
  | .ext _ _ _, _ => simp [sheetsOf, component, PNode.children, picks]
  | .node n i j cs, h =>
    simp only [sheetsOf, component, PNode.children, List.length_map]
    have e1 : (picks [.nt NT.StyleElement] cs).length =
        (cs.filter (fun c => [Label.nt NT.StyleElement].contains c.label)).length := by
      rw [← picks_val, List.length_map]
    have e2 := length_filterMap_ite (picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs)
      (fun c => decide (c.1.label = .nt NT.StyleElement))
      (fun c => style C c.1 (child_ok h c.2.1))
    simp only [decide_eq_true_eq] at e2
    rw [e1, e2]
    have e3 : ((picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).filter
        (fun c => decide (c.1.label = .nt NT.StyleElement))).length =
        (((picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).map (·.1)).filter
          (fun c => decide (c.label = .nt NT.StyleElement))).length := by
      rw [List.filter_map, List.length_map]
      rfl
    rw [e3, picks_val, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro c _
    by_cases hc : c.label = .nt NT.StyleElement
    · simp [hc]
    · simp [hc]

/-- Filling in the sheets keeps the span, attributes and content of every style when there are
    enough sheets (sec-style-element, sec-style-sheet-abstract-syntax). -/
theorem zip_map_styles (l : List Style) (sh : List StyleSheet) (hl : l.length ≤ sh.length) :
    ((l.zip sh).map fun (s, x) => { s with sheet := x }).map (fun s => (s.span, s.attributes, s.content)) =
      l.map (fun s => (s.span, s.attributes, s.content)) := by
  induction l generalizing sh with
  | nil => rfl
  | cons s l ih =>
    cases sh with
    | nil => simp at hl
    | cons x sh =>
      simp only [List.zip_cons_cons, List.map_cons, List.length_cons] at hl ⊢
      rw [ih sh (by omega)]

/-- The construction of a component succeeds only on a forest of one complete tree
    (sec-grammar-notation-goal). -/
theorem build_some (C : Ctx) (ts : Forest) (c₀ : Component) (h : build C ts = some c₀) :
    ∃ t, ∃ hok : Ok t, ts = [t] ∧ c₀ = component C t hok := by
  unfold build at h
  split at h
  · rename_i t
    split at h
    · rename_i hok
      cases h
      exact ⟨t, hok, rfl, rfl⟩
    · cases h
  · cases h

/-- **The styles are those of `Build.construct`** (sec-style-element,
    sec-style-sheet-abstract-syntax): every top-level `style` element keeps its span, attributes
    and content, and none is dropped; only its `sheet` is constructed. -/
theorem constructFull_styles (C : Ctx) (X : Ext) (c : Component) (h : constructFull C X = some c) :
    ∃ c₀, construct C X = some c₀ ∧
      c.styles.map (fun s => (s.span, s.attributes, s.content)) =
        c₀.styles.map (fun s => (s.span, s.attributes, s.content)) := by
  unfold constructFull at h
  unfold construct
  cases hp : parseForest C.S X with
  | none => rw [hp] at h; simp at h
  | some ts =>
    rw [hp] at h
    simp only [Option.bind_some]
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨c₀, hc₀, ?_⟩
    obtain ⟨t, hok, rfl, rfl⟩ := build_some C ts c₀ hc₀
    apply zip_map_styles
    rw [sheetsOf_length C t hok]
    exact Nat.le_refl _

/-- **Every style sheet is constructed from its parse tree** (sec-style-sheet-abstract-syntax):
    on an accepted source text, the `sheet` of every top-level `style` element is `sheetOf` of a
    complete `Css` node of the parse tree, never the empty sheet that `sheetsOf` uses for an
    incomplete tree or a missing `Css` node. -/
theorem constructFull_sheets (C : Ctx) (X : Ext) (c : Component) (h : constructFull C X = some c) :
    ∀ s ∈ c.styles, ∃ css : PNode, css.label = .nt NT.Css ∧ ∃ hc : OkC css, s.sheet = sheetOf C css hc := by
  unfold constructFull at h
  cases hp : parseForest C.S X with
  | none => rw [hp] at h; simp at h
  | some ts =>
    rw [hp] at h
    have hcss := parseForest_cssComplete C.S X hp
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, hok, rfl, rfl⟩ := build_some C ts c₀ hc₀
    intro s hs
    obtain ⟨⟨s₀, sh⟩, hm, rfl⟩ := List.mem_map.mp hs
    have hsh : sh ∈ sheetsOf C t := (List.of_mem_zip hm).2
    simp only [completeL, Bool.and_true] at hcss
    simp only [sheetsOf, List.mem_map] at hsh
    obtain ⟨st, _, rfl⟩ := hsh
    obtain ⟨stv, hstm, hlab⟩ := st
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hlab
    match t, hok, hcss, stv, hstm, hlab with
    | .node n i j cs, hok, hcss, .node m a b scs, hstm, hlab =>
      simp only [PNode.label, Label.nt.injEq] at hlab
      subst hlab
      have hcs' : PNode.node NT.StyleElement a b scs ∈ cs := hstm
      have hokS : Ok (.node NT.StyleElement a b scs) := child_ok hok hcs'
      have hcS : OkC (.node NT.StyleElement a b scs) := child_okC hcss hcs'
      have hhas : hasLabel [.nt NT.Css] scs = true := req_has hokS (by decide)
      obtain ⟨css, hcs⟩ := Option.isSome_iff_exists.mp (pick?_isSome _ _ hhas)
      simp only [PNode.children, hcs]
      have hcssOk : OkC css.1 := child_okC hcS css.2.1
      refine ⟨css.1, by simpa using css.2.2, hcssOk, ?_⟩
      simp [hcssOk]
    | .node n i j cs, _, _, .ext e a b, _, hlab => simp [PNode.label] at hlab
    | .ext _ _ _, _, _, _, hstm, _ => simp [PNode.children] at hstm

/-! ## Properties of the constructed selectors -/

/-- A complete node of the forest has a child labelled in each requirement (sec-style-sheet-abstract-syntax). -/
theorem picks_ne_nil_of_has (ls : List Label) (cs : Forest) (h : hasLabel ls cs = true) :
    picks ls cs ≠ [] := by
  induction cs with
  | nil => simp [hasLabel] at h
  | cons c cs ih =>
    simp only [picks]
    split
    · simp
    · rename_i hc
      have : hasLabel ls cs = true := by
        simp only [hasLabel, List.any_cons, Bool.or_eq_true] at h
        exact h.resolve_left hc
      simpa using ih this

/-- **A compound selector is a non-empty list of simple selectors** (sec-style-sheet-abstract-syntax):
    for every complete `CssCompoundSelector` node. -/
theorem compoundOf_ne_nil (C : Ctx) (i j : Nat) (cs : Forest)
    (h : OkC (.node NT.CssCompoundSelector i j cs)) :
    compoundOf C (.node NT.CssCompoundSelector i j cs) h ≠ [] := by
  have hl := reqC_has h (ls := [.nt NT.CssSimpleSelector]) (by decide)
  have hne : picks [.nt NT.CssSimpleSelector, .nt NT.CssNth] cs ≠ [] := by
    apply picks_ne_nil_of_has
    simp only [hasLabel, List.any_eq_true] at hl ⊢
    obtain ⟨c, hc, hcl⟩ := hl
    exact ⟨c, hc, by simp only [List.contains_cons, List.contains_nil, Bool.or_false] at hcl ⊢; simp [hcl]⟩
  rw [compoundOf]
  simpa using hne

/-- Every relative selector of `assemble` comes from a compound selector of the items (sec-style-sheet-abstract-syntax). -/
theorem assemble_mem (p : Option CssCombinator) (items : List ComplexItem) (r : CssRelativeSelector)
    (h : r ∈ assemble p items) : ∃ sp, ComplexItem.compound r.selectors sp ∈ items := by
  induction items generalizing p with
  | nil => simp [assemble] at h
  | cons x rest ih =>
    cases x with
    | comb c =>
      obtain ⟨sp, hsp⟩ := ih _ h
      exact ⟨sp, List.mem_cons_of_mem _ hsp⟩
    | compound s sp =>
      simp only [assemble, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨sp, List.mem_cons_self ..⟩
      · obtain ⟨sp', hsp⟩ := ih _ h
        exact ⟨sp', List.mem_cons_of_mem _ hsp⟩

/-- A child labelled in `ls` is picked (sec-grammar-notation-abstract-syntax). -/
theorem exists_mem_picks (ls : List Label) (cs : Forest) (c : PNode) (hc : c ∈ cs)
    (hl : ls.contains c.label = true) : ∃ d ∈ picks ls cs, d.1 = c := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [picks]
    rcases List.mem_cons.mp hc with rfl | hc'
    · split
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · rename_i hh; exact absurd hl hh
    · obtain ⟨e, he, rfl⟩ := ih hc'
      split
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩
      · exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩

/-- `assemble` gives a relative selector when there is a compound selector (sec-style-sheet-abstract-syntax). -/
theorem assemble_ne_nil (p : Option CssCombinator) (items : List ComplexItem)
    (h : ∃ x ∈ items, x.isCompound = true) : assemble p items ≠ [] := by
  intro he
  have hlen := assemble_length p items
  rw [he] at hlen
  obtain ⟨x, hx, hc⟩ := h
  have : x ∈ items.filter ComplexItem.isCompound := List.mem_filter.mpr ⟨hx, hc⟩
  have := List.length_pos_of_mem this
  simp at hlen
  omega

/-- **A complex selector has at least one relative selector** (sec-style-sheet-abstract-syntax):
    for every complete `CssComplexSelector` node. -/
theorem complexOf_ne_nil (C : Ctx) (i j : Nat) (cs : Forest)
    (h : OkC (.node NT.CssComplexSelector i j cs)) :
    (complexOf C (.node NT.CssComplexSelector i j cs) h).relatives ≠ [] := by
  have hl := reqC_has h (ls := [.nt NT.CssCompoundSelector]) (by decide)
  simp only [hasLabel, List.any_eq_true] at hl
  obtain ⟨c, hc, hcl⟩ := hl
  have hcl' : c.label = .nt NT.CssCompoundSelector := by
    simpa [List.contains_cons, List.contains_nil] using hcl
  obtain ⟨d, hd, rfl⟩ := exists_mem_picks [.nt NT.CssCombinatorSymbol, .nt NT.CssCombinator,
    .nt NT.CssPseudoCombinator, .nt NT.CssCompoundSelector, .nt NT.CssPseudoCompoundSelector] cs c hc
    (by rw [hcl']; decide)
  rw [complexOf]
  apply assemble_ne_nil
  refine ⟨_, List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩, ?_⟩
  simp only [hcl']
  split
  · rename_i hh; exact absurd hh (by decide)
  · split
    · rename_i hh; exact absurd hh (by decide)
    · rfl

/-- **A selector list has at least one complex selector** (sec-style-sheet-abstract-syntax): for
    every complete `CssSelectorList` node. -/
theorem selectorListOf_ne_nil (C : Ctx) (i j : Nat) (cs : Forest)
    (h : OkC (.node NT.CssSelectorList i j cs)) :
    (selectorListOf C (.node NT.CssSelectorList i j cs) h).selectors ≠ [] := by
  have hl := reqC_has h (ls := [.nt NT.CssComplexSelector]) (by decide)
  simp only [hasLabel, List.any_eq_true] at hl
  obtain ⟨c, hc, hcl⟩ := hl
  have hcl' : c.label = .nt NT.CssComplexSelector := by
    simpa [List.contains_cons, List.contains_nil] using hcl
  obtain ⟨d, hd, rfl⟩ := exists_mem_picks [.nt NT.CssComplexSelector, .nt NT.CssPseudoComplexSelector]
    cs c hc (by rw [hcl']; decide)
  rw [selectorListOf]
  simp only [ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff]
  intro he
  rw [he] at hd
  simp at hd

end SvelteSyntax.Full
