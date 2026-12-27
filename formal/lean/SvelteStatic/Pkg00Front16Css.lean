/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **what the early errors of a style sheet read**
  (sec-style-early-errors-list, notation.tests.whitespace-insignificant). The texts in a style sheet can
  contain the white space of `_`; `nSheet` (SvelteSyntax, Pkg00Front16SheetMap.lean) removes them, and
  the early errors are the same.
-/
import SvelteSyntax.Pkg00Front16SheetMap
import SvelteStatic.CodesCss

namespace SvelteStatic.Pkg00Front16

open SvelteCore SvelteStatic.Css SvelteSyntax.Pkg00Front16

local notation "ι" => SvelteSyntax.Pkg00Front16.Pm.id

theorem sp_id (s : Span) : gSpan ι s = s := rfl

theorem bare_n (s : CssSimpleSelector) : isBareGlobal (nSimple ι s) = isBareGlobal s := by
  cases s with
  | pseudoClass n a sp =>
    by_cases h : n = "global"
    · subst h; cases a <;> rfl
    · unfold isBareGlobal; split <;> split <;> simp_all [nSimple]
  | _ => rfl
theorem globalPseudo_n (s : CssSimpleSelector) : isGlobalPseudo (nSimple ι s) = isGlobalPseudo s := by
  cases s with
  | pseudoClass n a sp =>
    by_cases h : n = "global"
    · subst h; rfl
    · unfold isGlobalPseudo; split <;> split <;> simp_all [nSimple]
  | _ => rfl
theorem isType_n (s : CssSimpleSelector) : isType (nSimple ι s) = isType s := by cases s <;> rfl

theorem single_n (l : CssSelectorList) : singleRelatives (nList ι l) = singleRelatives l := by
  obtain ⟨cs, s⟩ := l
  simp only [singleRelatives, nList, nComplexes_map, List.all_map]
  congr 1
  funext c
  obtain ⟨rs, _⟩ := c
  simp [nComplex, nRelatives_map]

mutual
theorem unscoped_n : ∀ s, isUnscopedPseudoClass (nSimple ι s) = isUnscopedPseudoClass s
  | .nesting _ | .type _ _ _ | .id _ _ | .class_ _ _ | .attribute _ _ _ _ _ | .pseudoElement _ _ _
  | .nth _ _ | .percentage _ _ => rfl
  | .pseudoClass n none sp => by simp only [nSimple, nOptList, isUnscopedPseudoClass]
  | .pseudoClass n (some l) sp => by
    simp only [nSimple, nOptList, isUnscopedPseudoClass, allList_n l, single_n]
theorem allList_n : ∀ l, allGlobalList (nList ι l) = allGlobalList l
  | ⟨cs, _⟩ => by simp only [nList, allGlobalList, allComplexes_n cs]
theorem allComplexes_n : ∀ l, allGlobalComplexes (nComplexes ι l) = allGlobalComplexes l
  | [] => rfl
  | ⟨rs, _⟩ :: cs => by
    simp only [nComplexes, nComplex, allGlobalComplexes, allRelatives_n rs, allComplexes_n cs]
theorem allRelatives_n : ∀ l, allGlobalRelatives (nRelatives ι l) = allGlobalRelatives l
  | [] => rfl
  | r :: rs => by simp only [nRelatives, allGlobalRelatives, isGlobal_n r, allRelatives_n rs]
theorem isGlobal_n : ∀ r, isGlobalRelative (nRelative ι r) = isGlobalRelative r
  | ⟨_, [], _⟩ => rfl
  | ⟨_, s :: ss, _⟩ => by
    have := allSimples_n (s :: ss)
    simp only [nSimples] at this
    simp only [nRelative, nSimples, isGlobalRelative, globalPseudo_n, bare_n, this]
theorem allSimples_n : ∀ l, allUnscopedOrElement (nSimples ι l) = allUnscopedOrElement l
  | [] => rfl
  | s :: ss => by
    have h := unscoped_n s
    simp only [nSimples, allUnscopedOrElement, allSimples_n ss]
    cases s <;> first | rfl | (simp only [nSimple] at h ⊢; rw [h])
end

/-- A complex selector with the information on arguments. -/
def nPair (p : CssComplexSelector × Bool) : CssComplexSelector × Bool := (nComplex ι p.1, p.2)

mutual
theorem complexes_n (b : Bool) : ∀ l, complexesOf b (nList ι l) = (complexesOf b l).map nPair
  | ⟨cs, _⟩ => by simp only [nList, complexesOf, complexesList_n b cs]
theorem complexesList_n (b : Bool) : ∀ l, complexesOfList b (nComplexes ι l) = (complexesOfList b l).map nPair
  | [] => rfl
  | ⟨rs, _⟩ :: cs => by
    simp only [nComplexes, nComplex, complexesOfList, complexesRel_n rs, complexesList_n b cs, List.map_append,
      List.map_cons, nPair]
theorem complexesRel_n : ∀ l, complexesOfRelatives (nRelatives ι l) = (complexesOfRelatives l).map nPair
  | [] => rfl
  | ⟨_, ss, _⟩ :: rs => by
    simp only [nRelatives, nRelative, complexesOfRelatives, complexesSimples_n ss, complexesRel_n rs, List.map_append]
theorem complexesSimples_n : ∀ l, complexesOfSimples (nSimples ι l) = (complexesOfSimples l).map nPair
  | [] => rfl
  | .nesting _ :: ss | .type _ _ _ :: ss | .id _ _ :: ss | .class_ _ _ :: ss | .attribute _ _ _ _ _ :: ss
  | .pseudoElement _ _ _ :: ss | .nth _ _ :: ss | .percentage _ _ :: ss | .pseudoClass _ none _ :: ss => by
    simp only [nSimples, nSimple, nOptList, complexesOfSimples, complexesSimples_n ss]
  | .pseudoClass _ (some l) _ :: ss => by
    simp only [nSimples, nSimple, nOptList, complexesOfSimples, complexesSimples_n ss, complexes_n true l,
      List.map_append]
end

theorem rel_sel (r : CssRelativeSelector) : (nRelative ι r).selectors = r.selectors.map (nSimple ι) := by
  obtain ⟨_, ss, _⟩ := r; exact nSimples_map _ _
theorem rel_span (r : CssRelativeSelector) : (nRelative ι r).span = r.span := by obtain ⟨_, ss, _⟩ := r; rfl
theorem rel_comb (r : CssRelativeSelector) : (nRelative ι r).combinator = r.combinator := by
  obtain ⟨_, ss, _⟩ := r; rfl
theorem com_rel (c : CssComplexSelector) : (nComplex ι c).relatives = c.relatives.map (nRelative ι) := by
  obtain ⟨rs, _⟩ := c; exact nRelatives_map _ _
theorem list_sel (l : CssSelectorList) : (nList ι l).selectors = l.selectors.map (nComplex ι) := by
  obtain ⟨cs, _⟩ := l; exact nComplexes_map _ _
theorem list_span (l : CssSelectorList) : (nList ι l).span = l.span := by obtain ⟨cs, _⟩ := l; rfl

theorem nesting_n (l : CssSelectorList) : nestingSpans (nList ι l) = nestingSpans l := by
  simp only [nestingSpans, complexes_n, List.flatMap_map, nPair, com_rel, rel_sel, List.filterMap_map]
  congr 1; funext p; congr 1; funext r; congr 1; funext s
  cases s <;> rfl

theorem starts_n (r : CssRelativeSelector) : startsGlobalBlock (nRelative ι r) = startsGlobalBlock r := by
  simp only [startsGlobalBlock, rel_sel, List.head?_map, Option.any_map]
  congr 1; funext s; exact bare_n s

theorem lone_n (c : CssComplexSelector) : isLoneGlobal (nComplex ι c) = isLoneGlobal c := by
  unfold isLoneGlobal
  rw [com_rel]
  match c.relatives with
  | [] | _ :: _ :: _ => rfl
  | [r] =>
    simp only [List.map_cons, List.map_nil, rel_sel]
    match r.selectors with
    | [] | _ :: _ :: _ => rfl
    | [s] => exact bare_n s

theorem blockRule_n (l : CssSelectorList) : isGlobalBlockRule (nList ι l) = isGlobalBlockRule l := by
  simp only [isGlobalBlockRule, list_sel, List.any_map]
  congr 1; funext c
  simp only [Function.comp, com_rel, List.any_map]
  congr 1; funext r; exact starts_n r

theorem loneBlock_n (l : CssSelectorList) : isLoneGlobalBlock (nList ι l) = isLoneGlobalBlock l := by
  unfold isLoneGlobalBlock
  rw [list_sel]
  match l.selectors with
  | [] | _ :: _ :: _ => rfl
  | [c] => exact lone_n c

theorem first_n (c : CssComplexSelector) :
    firstGlobal (nComplex ι c) = (firstGlobal c).map fun p => (nRelative ι p.1, p.2) := by
  simp only [firstGlobal, com_rel, List.zipIdx_map, List.find?_map]
  congr 2
  funext p; exact isGlobal_n p.1

theorem simpleSpan_n (s : CssSimpleSelector) (h : isGlobalPseudo s = true) :
    simpleSpan (nSimple ι s) = simpleSpan s := by
  cases s <;> first | rfl | cases h

/-- The arguments of a pseudo-class (sec-style-early-errors-global-function). -/
def argsOf : CssSimpleSelector → Option CssSelectorList
  | .pseudoClass _ a _ => a
  | _ => none

theorem args_n (s : CssSimpleSelector) : argsOf (nSimple ι s) = (argsOf s).map (nList ι) := by
  cases s with
  | pseudoClass n a sp => cases a <;> rfl
  | _ => rfl

theorem head_n (l : CssSelectorList) :
    (((nList ι l).selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?)) =
      ((l.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?)).map (nSimple ι) := by
  rw [list_sel, List.head?_map]
  cases l.selectors.head? with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.bind_some, com_rel, List.head?_map]
    cases c.relatives.head? with
    | none => rfl
    | some r => simp only [Option.map_some, Option.bind_some, rel_sel, List.head?_map]

theorem complexDiags_eq (c : CssComplexSelector) (inArgs : Bool) : complexDiags c inArgs =
  (match firstGlobal c with
   | some (r, _) =>
     if inArgs && startsGlobalBlock r then [xdiag .css_global_block_invalid_placement r.span] else []
   | none => []) ++
  (match firstGlobal c with
   | some (r, i) =>
     if r.selectors.head?.any (fun s => (argsOf s).isSome) && i != 0 && i + 1 != c.relatives.length &&
        (c.relatives.drop (i + 1)).any (!isGlobalRelative ·)
     then [xdiag .css_global_invalid_placement r.span] else []
   | none => []) ++
  c.relatives.flatMap (fun r => r.selectors.zipIdx.flatMap (fun p =>
    if !isGlobalPseudo p.1 then [] else
    (match argsOf p.1 with
     | some l =>
       if p.2 != 0 && ((l.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?)).any isType
       then [xdiag .css_global_invalid_selector_list (simpleSpan p.1)] else []
     | none => []) ++
    (if (r.selectors[p.2 + 1]?).any isType then
      [xdiag .css_type_selector_invalid_placement (simpleSpan p.1)] else []) ++
    (match argsOf p.1 with
     | some l =>
       if l.selectors.length > 1 && (c.relatives.length > 1 || r.selectors.length > 1) then
         [xdiag .css_global_invalid_selector (simpleSpan p.1)] else []
     | none => []))) := by
  have e : (fun s : CssSimpleSelector => match s with | .pseudoClass _ (some _) _ => true | _ => false) =
      fun s => (argsOf s).isSome := by
    funext s
    cases s with
    | pseudoClass n a sp => cases a <;> rfl
    | _ => rfl
  unfold complexDiags
  dsimp only
  rw [← e]
  congr 1

theorem complexDiags_n (c : CssComplexSelector) (b : Bool) : complexDiags (nComplex ι c) b = complexDiags c b := by
  rw [complexDiags_eq, complexDiags_eq, first_n, com_rel]
  congr 1
  · cases firstGlobal c with
    | none => rfl
    | some p =>
      obtain ⟨r, i⟩ := p
      have hd : (fun r => !isGlobalRelative (nRelative ι r)) = fun r => !isGlobalRelative r := by
        funext r; rw [isGlobal_n]
      have ha : (fun s => ((argsOf (nSimple ι s)).isSome)) = fun s => (argsOf s).isSome := by
        funext s; rw [args_n]; simp
      simp only [Option.map_some, starts_n, rel_span, rel_sel, List.head?_map, Option.any_map, List.length_map,
        ← List.map_drop, List.any_map, Function.comp_def, hd, ha]
  · rw [List.flatMap_map]
    congr 1; funext r
    rw [rel_sel, List.zipIdx_map, List.flatMap_map]
    congr 1; funext p
    obtain ⟨s, i⟩ := p
    simp only [Prod.map, id, globalPseudo_n, args_n, List.getElem?_map, List.length_map]
    by_cases hp : isGlobalPseudo s = true
    · rw [simpleSpan_n _ hp]
      have ht : (r.selectors[i + 1]?.map (nSimple ι)).any isType = (r.selectors[i + 1]?).any isType := by
        cases r.selectors[i + 1]? with
        | none => rfl
        | some s => exact isType_n s
      rw [ht]
      cases argsOf s with
      | none => rfl
      | some l =>
        have hh : ∀ o : Option CssSimpleSelector, (o.map (nSimple ι)).any isType = o.any isType := by
          intro o; cases o with
          | none => rfl
          | some s => exact isType_n s
        simp only [Option.map_some, head_n, hh]
        simp only [list_sel, List.length_map]
    · simp only [Bool.not_eq_true] at hp; simp [hp]

/-- The nesting selector that is allowed (css.nesting.placement): `:global(&)` alone. -/
def exemptOf (l : CssSelectorList) : Option Span :=
  match l.selectors with
    | [c] => match c.relatives.head? with
      | some r => match r.selectors with
        | [.pseudoClass "global" (some a) _] =>
          match (a.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?) with
          | some (.nesting nsp) => some nsp
          | _ => none
        | _ => none
      | none => none
    | _ => none

theorem exempt_n (l : CssSelectorList) : exemptOf (nList ι l) = exemptOf l := by
  unfold exemptOf
  rw [list_sel]
  match l.selectors with
  | [] | _ :: _ :: _ => rfl
  | [c] =>
    simp only [List.map_cons, List.map_nil, com_rel, List.head?_map]
    cases c.relatives.head? with
    | none => rfl
    | some r =>
      simp only [Option.map_some, rel_sel]
      match r.selectors with
      | [] => rfl
      | _ :: _ :: _ => simp
      | [s] =>
        cases s with
        | pseudoClass n a sp =>
          by_cases h : n = "global"
          · subst h
            cases a with
            | none => rfl
            | some a =>
              simp only [List.map_cons, List.map_nil, nSimple, nOptList, head_n]
              cases (a.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?) with
              | none => rfl
              | some s => cases s <;> rfl
          · simp only [List.map_cons, List.map_nil, nSimple]
            split
            · rename_i he; simp only [List.cons.injEq, CssSimpleSelector.pseudoClass.injEq] at he; exact absurd he.1.1 h
            · split
              · rename_i he; simp only [List.cons.injEq, CssSimpleSelector.pseudoClass.injEq] at he; exact absurd he.1.1 h
              · rfl
        | _ => rfl

theorem ruleDiags_n (hp pl : Bool) (l : CssSelectorList) (b : List CssNode) (sp : Span) :
    ruleDiags hp pl (nList ι l) (nNodes ι b) sp = ruleDiags hp pl l b sp := by
  have hb : (nNodes ι b).any (fun | .declaration _ => true | _ => false) =
      b.any (fun | .declaration _ => true | _ => false) := by
    rw [nNodes_map, List.any_map]; congr 1; funext n
    cases n with
    | rule r => obtain ⟨_, _, _⟩ := r; rfl
    | atRule r => obtain ⟨_, _, _, _⟩ := r; rfl
    | declaration => rfl
  have he := exempt_n l
  unfold exemptOf at he
  rw [list_sel] at he
  have hc : (complexesOf false (nList ι l)).flatMap (fun (c, inArgs) => complexDiags c inArgs) =
      (complexesOf false l).flatMap (fun (c, inArgs) => complexDiags c inArgs) := by
    rw [complexes_n, List.flatMap_map]; congr 1; funext p; exact complexDiags_n _ _
  have hf : ∀ r : CssRelativeSelector, (nRelative ι r).selectors.zipIdx.find? (fun (s, _) => isBareGlobal s) =
      (r.selectors.zipIdx.find? (fun (s, _) => isBareGlobal s)).map (Prod.map (nSimple ι) id) := by
    intro r
    rw [rel_sel, List.zipIdx_map, List.find?_map]
    congr 2; funext p; exact bare_n p.1
  unfold ruleDiags
  dsimp only
  rw [nesting_n, blockRule_n, loneBlock_n, list_span, list_sel]
  congr 1
  congr 1
  · congr 1
    rotate_left
    · cases hp with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        congr 2; funext nsp; congr 1
    congr 1
    congr 1
    rotate_left
    · exact congrArg (fun b => if (isLoneGlobalBlock l && b) = true then _ else _) hb
    congr 1
    · rw [List.flatMap_map]
      congr 1; funext c
      rw [com_rel, List.zipIdx_map, List.flatMap_map]
      congr 1; funext p
      obtain ⟨r, i⟩ := p
      simp only [Prod.map, id, starts_n, hf, rel_span, rel_comb, lone_n, List.length_map]
      congr 1
      congr 1
      congr 1
      · simp only [rel_sel, List.length_map]
      · cases r.selectors.zipIdx.find? (fun (s, _) => isBareGlobal s) <;> rfl
    · rw [List.any_map]
      have : ((fun c : CssComplexSelector => !c.relatives.any startsGlobalBlock) ∘ nComplex ι) =
          fun c => !c.relatives.any startsGlobalBlock := by
        funext c
        simp only [Function.comp, com_rel, List.any_map]
        congr 2; funext r; exact starts_n r
      rw [this]
  · congr 1
    rw [List.filterMap_map]
    congr 1; funext c
    simp only [Function.comp, com_rel, List.head?_map]
    cases c.relatives.head? with
    | none => rfl
    | some r => simp only [Option.map_some, rel_comb, rel_span]

mutual
theorem nodesDiags_n (hp pl : Bool) : ∀ ns, nodesDiags hp pl (nNodes ι ns) = nodesDiags hp pl ns
  | [] => rfl
  | n :: ns => by simp only [nNodes, nodesDiags, nodeDiags_n hp pl n, nodesDiags_n hp pl ns]
theorem nodeDiags_n (hp pl : Bool) : ∀ n, nodeDiags hp pl (nNode ι n) = nodeDiags hp pl n
  | .rule ⟨l, b, sp⟩ => by
    simp only [nNode, nodeDiags, ruleDiags_n, sp_id, loneBlock_n, nodesDiags_n _ _ b]
  | .atRule ⟨_, _, some b, _⟩ => by simp only [nNode, nOptNodes, nodeDiags, nodesDiags_n hp pl b]
  | .atRule ⟨_, _, none, _⟩ => by simp only [nNode, nOptNodes, nodeDiags]
  | .declaration _ => by simp only [nNode, nodeDiags]
end

/-- **The early errors of a style sheet do not read its texts** (sec-style-early-errors-list). -/
theorem sheetDiags_n (s : StyleSheet) : sheetDiags (nSheet ι s) = sheetDiags s := nodesDiags_n _ _ _

end SvelteStatic.Pkg00Front16
