/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: the early errors of style sheets
  (sec-style-early-errors-list) that `SvelteStatic.Css.sheetDiags` gives, the definition that the
  subcommands `check-codes` and `check-unified` run on the style sheet of a component. It gives the
  same codes as `sheetErrors` on the style sheet of the analysis (`Pkg17Styling01.ofSheet`), so the
  conditions of the requirements (`Pkg17Styling03.lean`) are those of its codes too.

  `sheetDiags` tells the nesting selectors of a rule apart by their spans, so for an arbitrary abstract
  style sheet css.nesting.placement (and no other code) needs the hypothesis `distinctNesting`: no two
  of them have the same span. `Pkg17Styling03Source.lean` proves that every style sheet read from a source
  text satisfies it.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling03Iff
import SvelteStyle.Pkg17Styling01
import SvelteStatic.CodesCss

namespace SvelteStyle.Pkg17Styling03

open SvelteStyle SvelteCore SvelteStatic
open SvelteStyle.Pkg17Styling01 (ofComb ofSimple ofArgs ofComplexes ofRelatives ofSimples ofNode ofNodes ofSheet)

/-! ## The style sheet of the analysis -/

/-- `ofRelatives` on one relative selector (sec-style-sheet-abstract-syntax). -/
def ofRel (r : CssRelativeSelector) : Rel := ⟨r.span.start, r.combinator.map ofComb, ofSimples r.selectors⟩

/-- `ofComplexes` on one complex selector (sec-style-sheet-abstract-syntax). -/
def ofCx (c : CssComplexSelector) : Cx := ⟨c.span.start, ofRelatives c.relatives⟩

theorem ofSimples_map (l : List CssSimpleSelector) : ofSimples l = l.map ofSimple := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [ofSimples, ih]; rfl

theorem ofRelatives_map (l : List CssRelativeSelector) : ofRelatives l = l.map ofRel := by
  induction l with
  | nil => rfl
  | cons r l ih => obtain ⟨c, ss, sp⟩ := r; rw [ofRelatives, ih]; rfl

theorem ofComplexes_map (l : List CssComplexSelector) : ofComplexes l = l.map ofCx := by
  induction l with
  | nil => rfl
  | cons c l ih => obtain ⟨rs, sp⟩ := c; rw [ofComplexes, ih]; rfl

theorem isBare_of (s : CssSimpleSelector) : (ofSimple s).isBareGlobal = Css.isBareGlobal s := by
  cases s with
  | pseudoClass n a sp =>
    cases a with
    | none => rw [ofSimple, ofArgs]; unfold Simple.isBareGlobal Css.isBareGlobal; split <;> split <;> simp_all
    | some l => obtain ⟨cs, sp'⟩ := l; simp [ofSimple, ofArgs, Simple.isBareGlobal, Css.isBareGlobal]
  | _ => rfl

theorem isType_of (s : CssSimpleSelector) : (ofSimple s).isType = Css.isType s := by
  cases s <;> rfl

theorem starts_of (r : CssRelativeSelector) : (ofRel r).startsBlock = Css.startsGlobalBlock r := by
  obtain ⟨c, ss, sp⟩ := r
  cases ss with
  | nil => rfl
  | cons s ss => simp [ofRel, ofSimples, Rel.startsBlock, Css.startsGlobalBlock, isBare_of]

theorem single_of (l : List CssComplexSelector) :
    cxsAllSingle (ofComplexes l) = l.all (·.relatives.length == 1) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨rs, sp⟩ := c
    simp [ofComplexes, cxsAllSingle, ih, ofRelatives_map]

mutual

theorem unscoped_of (s : CssSimpleSelector) : (ofSimple s).unscopedPC = Css.isUnscopedPseudoClass s := by
  match s with
  | .pseudoClass n none sp => simp [ofSimple, ofArgs, Simple.unscopedPC, Css.isUnscopedPseudoClass]
  | .pseudoClass n (some ⟨cs, sp'⟩) sp =>
    have e : Css.allGlobalList ⟨cs, sp'⟩ = Css.allGlobalComplexes cs := by rw [Css.allGlobalList]
    simp only [ofSimple, ofArgs, Simple.unscopedPC, Css.isUnscopedPseudoClass,
      allGlobal_of cs, single_of cs, Css.singleRelatives]
    rw [← e]
    cases Css.allGlobalList ⟨cs, sp'⟩ with
    | true => simp
    | false =>
      by_cases h1 : n = "has"
      · simp [h1]
      by_cases h2 : n = "is"
      · simp [h2]
      by_cases h3 : n = "where"
      · simp [h3]
      by_cases h4 : n = "not"
      · simp [h4]
      simp [h1, h2, h3, h4]
  | .nesting _ => rfl
  | .type _ _ _ => rfl
  | .id _ _ => rfl
  | .class_ _ _ => rfl
  | .attribute _ _ _ _ _ => rfl
  | .pseudoElement _ _ _ => rfl
  | .nth _ _ => rfl
  | .percentage _ _ => rfl

theorem allGlobal_of (l : List CssComplexSelector) : cxsAllGlobal (ofComplexes l) = Css.allGlobalComplexes l := by
  match l with
  | [] => rfl
  | ⟨rs, sp⟩ :: cs => simp only [ofComplexes, cxsAllGlobal, Css.allGlobalComplexes, relsGlobal_of rs, allGlobal_of cs]

theorem relsGlobal_of (l : List CssRelativeSelector) : relsAllGlobal (ofRelatives l) = Css.allGlobalRelatives l := by
  match l with
  | [] => rfl
  | ⟨c, ss, sp⟩ :: rs =>
    simp only [ofRelatives, relsAllGlobal, Css.allGlobalRelatives, relsGlobal_of rs, selsGlobal_of c ss sp]

theorem selsGlobal_of (c : Option CssCombinator) (ss : List CssSimpleSelector) (sp : Span) :
    selsGlobal (ofSimples ss) = Css.isGlobalRelative ⟨c, ss, sp⟩ := by
  match ss with
  | [] => simp [ofSimples, selsGlobal, Css.isGlobalRelative]
  | s :: ss =>
    have ih := orPE_of ss
    match s with
    | .pseudoClass n none sp' =>
      by_cases h : n = "global"
      · subst h; simp [ofSimples, ofSimple, ofArgs, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo, Css.isBareGlobal]
      · simp [ofSimples, ofSimple, ofArgs, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo, h]
    | .pseudoClass n (some ⟨cs, sp''⟩) sp' =>
      by_cases h : n = "global"
      · subst h
        simp [ofSimples, ofSimple, ofArgs, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo,
          Css.isBareGlobal, Css.allUnscopedOrElement, ih, Css.isUnscopedPseudoClass]
      · simp [ofSimples, ofSimple, ofArgs, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo, h]
    | .nesting _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .type _ _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .id _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .class_ _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .attribute _ _ _ _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .pseudoElement _ _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .nth _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]
    | .percentage _ _ => simp [ofSimples, ofSimple, selsGlobal, Css.isGlobalRelative, Css.isGlobalPseudo]

theorem orPE_of (ss : List CssSimpleSelector) : selsUnscopedOrPE (ofSimples ss) = Css.allUnscopedOrElement ss := by
  match ss with
  | [] => rfl
  | s :: ss =>
    have h1 := unscoped_of s
    have h2 := orPE_of ss
    cases s <;>
      simp_all [ofSimples, selsUnscopedOrPE, Css.allUnscopedOrElement, ofSimple, Simple.isPE]

end

theorem global_of (r : CssRelativeSelector) : (ofRel r).isGlobal = Css.isGlobalRelative r := by
  obtain ⟨c, ss, sp⟩ := r; exact selsGlobal_of c ss sp

/-! ## The codes of diagnostics -/

/-- The code of an early error of style sheets, as Annex C writes it (sec-style-early-errors-list); the
    empty text for every other code. -/
def text : AnyCode → String
  | .ext .css_global_block_invalid_modifier_start => "css_global_block_invalid_modifier_start"
  | .ext .css_global_block_invalid_modifier => "css_global_block_invalid_modifier"
  | .ext .css_global_block_invalid_combinator => "css_global_block_invalid_combinator"
  | .ext .css_global_block_invalid_list => "css_global_block_invalid_list"
  | .ext .css_global_block_invalid_declaration => "css_global_block_invalid_declaration"
  | .ext .css_global_block_invalid_placement => "css_global_block_invalid_placement"
  | .ext .css_global_invalid_placement => "css_global_invalid_placement"
  | .ext .css_global_invalid_selector_list => "css_global_invalid_selector_list"
  | .ext .css_type_selector_invalid_placement => "css_type_selector_invalid_placement"
  | .ext .css_global_invalid_selector => "css_global_invalid_selector"
  | .ext .css_nesting_selector_invalid_placement => "css_nesting_selector_invalid_placement"
  | .ext .css_selector_invalid => "css_selector_invalid"
  | _ => ""

/-- The codes of a list of diagnostics. -/
def texts (ds : List XDiagnostic) : List String := ds.map (fun d => text d.code)

theorem texts_append (a b : List XDiagnostic) : texts (a ++ b) = texts a ++ texts b := by simp [texts]

theorem texts_flatMap {α : Type} (l : List α) (f : α → List XDiagnostic) :
    texts (l.flatMap f) = l.flatMap (fun a => texts (f a)) := by simp [texts, List.map_flatMap]

theorem texts_ite (b : Prop) [Decidable b] (c : XCode) (sp : Span) :
    texts (if b then [xdiag c sp] else []) = if b then [text (.ext c)] else [] := by
  by_cases h : b <;> simp [h, texts, xdiag]

/-! ## The errors of a complex selector -/

theorem findIdx_of (l : List CssRelativeSelector) :
    (ofRelatives l).findIdx? Rel.isGlobal = l.findIdx? Css.isGlobalRelative := by
  rw [ofRelatives_map, List.findIdx?_map]
  congr 1
  funext r; exact global_of r

theorem find_zipIdx {α : Type} (p : α → Bool) (pre : List α) (g : α) (post : List α) (n : Nat)
    (hg : p g = true) (hpre : ∀ r ∈ pre, p r = false) :
    ((pre ++ g :: post).zipIdx n).find? (fun (r, _) => p r) = some (g, n + pre.length) := by
  induction pre generalizing n with
  | nil => simp [hg]
  | cons a pre ih =>
    have ha := hpre a List.mem_cons_self
    simp only [List.cons_append, List.zipIdx_cons, List.find?_cons, ha]
    rw [ih (n + 1) (fun r hr => hpre r (List.mem_cons_of_mem _ hr))]
    simp; omega

theorem find_zipIdx_none {α : Type} (p : α → Bool) (l : List α) (n : Nat) (h : ∀ r ∈ l, p r = false) :
    (l.zipIdx n).find? (fun (r, _) => p r) = none := by
  rw [List.find?_eq_none]
  rintro ⟨r, k⟩ hr
  have := h r (List.fst_mem_of_mem_zipIdx hr)
  simp [this]

theorem headType_of (l : CssSelectorList) (k : Nat) :
    (match (some (ofComplexes l.selectors) : Option (List Cx)) with
      | some (⟨_, ⟨_, _, f :: _⟩ :: _⟩ :: _) =>
        if f.isType && k != 0 then ["css_global_invalid_selector_list"] else []
      | _ => []) =
    if (k != 0 && ((l.selectors.head?.bind (·.relatives.head?)).bind (·.selectors.head?)).any Css.isType) = true
      then ["css_global_invalid_selector_list"] else [] := by
  obtain ⟨cs, sp⟩ := l
  match cs with
  | [] => simp [ofComplexes]
  | ⟨[], _⟩ :: _ => simp [ofComplexes, ofRelatives]
  | ⟨⟨_, [], _⟩ :: _, _⟩ :: _ => simp [ofComplexes, ofRelatives, ofSimples]
  | ⟨⟨_, f :: _, _⟩ :: _, _⟩ :: _ =>
    simp only [ofComplexes, ofRelatives, ofSimples, isType_of]
    simp [and_comm]

theorem next_of (ss : List CssSimpleSelector) (k : Nat) :
    (((ofSimples ss)[k + 1]?.map Simple.isType).getD false) = (ss[k + 1]?).any Css.isType := by
  rw [ofSimples_map, List.getElem?_map]
  cases ss[k + 1]? <;> simp [isType_of]

/-- The codes of a complex selector are those of `cxOwnErrs`, without css.selector.leading-combinator,
    which `SvelteStatic.Css.ruleDiags` checks for the rule. -/
theorem texts_complexDiags (c : CssComplexSelector) (ia : Bool) :
    texts (Css.complexDiags c ia) = cxOwnErrs true ia (ofCx c) := by
  obtain ⟨rels, sp⟩ := c
  unfold Css.complexDiags cxOwnErrs
  simp only [texts_append, texts_flatMap, ofCx, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, List.append_nil, Css.firstGlobal, findIdx_of]
  congr 1
  · rcases find_split Css.isGlobalRelative rels with ⟨h1, h2⟩ | ⟨pre, g, post, h1, h2, h3, h4⟩
    · rw [h1, find_zipIdx_none _ _ _ h2]; rfl
    · have hz := find_zipIdx Css.isGlobalRelative pre g post 0 h2 h3
      rw [← h1] at hz
      have hget : (ofRelatives rels)[pre.length]? = some (ofRel g) := by
        rw [ofRelatives_map, List.getElem?_map, h1]; simp
      have hlen : (ofRelatives rels).length = rels.length := by rw [ofRelatives_map]; simp
      have hany : ((ofRelatives rels).drop (pre.length + 1)).any (fun r => !r.isGlobal) =
          (rels.drop (pre.length + 1)).any (fun r => !Css.isGlobalRelative r) := by
        rw [ofRelatives_map, ← List.map_drop, List.any_map]
        congr 1; funext r; simp [global_of]
      have hargs : (((ofRel g).sels.head?.map fun s => match s with
            | .pc "global" (some _) => true
            | _ => false).getD false) =
          g.selectors.head?.any (fun | .pseudoClass _ (some _) _ => true | _ => false) := by
        have hg : Css.isGlobalRelative g = true := h2
        obtain ⟨cb, ss, sp'⟩ := g
        cases ss with
        | nil => rfl
        | cons s ss =>
          have hp : Css.isGlobalPseudo s = true := by
            cases hs : Css.isGlobalPseudo s with
            | true => rfl
            | false => simp [Css.isGlobalRelative, hs] at hg
          cases s with
          | pseudoClass n a sp'' =>
            have hn : n = "global" := by
              unfold Css.isGlobalPseudo at hp; split at hp
              · rename_i h; cases h; rfl
              · cases hp
            subst hn
            cases a with
            | none => rfl
            | some l => obtain ⟨cs, _⟩ := l; rfl
          | _ => cases hp
      rw [hz, h4]
      simp only [Nat.zero_add, hget, hlen, hany, Option.map_some, Option.getD_some, Option.bind_some,
        starts_of, texts_ite]
      congr 1
      refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
      exact congrArg (· = true) (congr (congrArg and (congr (congrArg and (congr (congrArg and hargs.symm) rfl)) rfl)) rfl)
  · rw [ofRelatives_map, List.flatMap_map]
    congr 1; funext r
    show _ = (ofSimples r.selectors).zipIdx.flatMap fun p => globalSimpleErrs ⟨sp.start, rels.map ofRel⟩ (ofRel r) p.2 p.1
    rw [ofSimples_map, List.zipIdx_map, List.flatMap_map]
    congr 1; funext ⟨s, k⟩
    have hlen : (rels.map ofRel).length = rels.length := by simp
    have hlen' : (ofRel r).sels.length = r.selectors.length := by simp [ofRel, ofSimples_map]
    show texts _ = globalSimpleErrs _ (ofRel r) k (ofSimple s)
    cases hp : Css.isGlobalPseudo s with
    | false =>
      have : ∀ a, ofSimple s ≠ .pc "global" a := by
        intro a h
        cases s with
        | pseudoClass n b sp' => simp only [ofSimple, Simple.pc.injEq] at h; simp [h.1, Css.isGlobalPseudo] at hp
        | _ => simp [ofSimple] at h
      have h2 : globalSimpleErrs ⟨sp.start, rels.map ofRel⟩ (ofRel r) k (ofSimple s) = [] := by
        unfold globalSimpleErrs
        split
        · rename_i h; exact absurd h (this _)
        · rfl
      rw [h2]; simp [texts]
    | true =>
      cases s with
      | pseudoClass n a sp' =>
        have hn : n = "global" := by
          unfold Css.isGlobalPseudo at hp; split at hp
          · rename_i h; cases h; rfl
          · cases hp
        subst hn
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, texts_append, texts_ite, ofSimple]
        cases a with
        | none =>
          simp only [ofArgs, globalSimpleErrs, ofRel, next_of, List.nil_append, List.append_nil]
          simp [texts, text]
        | some l =>
          have h1 := headType_of l k
          have h3 : ofArgs (some l) = some (ofComplexes l.selectors) := by
            obtain ⟨cs, spl⟩ := l; rw [ofArgs]
          rw [h3]
          have h4 : (ofComplexes l.selectors).length = l.selectors.length := by simp [ofComplexes_map]
          unfold globalSimpleErrs
          refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_
          · rw [texts_ite]; exact h1.symm
          · show _ = if ((ofSimples r.selectors)[k + 1]?.map Simple.isType).getD false = true then _ else _
            rw [next_of]; rfl
          · rw [texts_ite]
            simp only [hlen, hlen', h4]; rfl
      | _ => cases hp

mutual

/-- The codes of the complex selectors of a selector list and of its pseudo-class arguments are those
    of `cxsErrs`, without css.selector.leading-combinator. -/
theorem texts_complexes (ia : Bool) (cs : List CssComplexSelector) :
    texts ((Css.complexesOfList ia cs).flatMap fun (c, a) => Css.complexDiags c a) =
      cxsErrs true ia (ofComplexes cs) := by
  match cs with
  | [] => simp [Css.complexesOfList, texts, ofComplexes, cxsErrs]
  | ⟨rs, sp⟩ :: cs =>
    simp only [Css.complexesOfList, List.cons_append, List.flatMap_cons, List.flatMap_append,
      texts_append, ofComplexes, cxsErrs, texts_complexes ia cs, texts_relatives rs, texts_complexDiags,
      List.append_assoc]
    rfl

theorem texts_relatives (rs : List CssRelativeSelector) :
    texts ((Css.complexesOfRelatives rs).flatMap fun (c, a) => Css.complexDiags c a) =
      relsArgErrs true (ofRelatives rs) := by
  match rs with
  | [] => simp [Css.complexesOfRelatives, texts, ofRelatives, relsArgErrs]
  | ⟨c, ss, sp⟩ :: rs =>
    simp only [Css.complexesOfRelatives, List.flatMap_append, texts_append, ofRelatives, relsArgErrs,
      texts_simples ss, texts_relatives rs]

theorem texts_simples (ss : List CssSimpleSelector) :
    texts ((Css.complexesOfSimples ss).flatMap fun (c, a) => Css.complexDiags c a) =
      selsArgErrs true (ofSimples ss) := by
  match ss with
  | [] => simp [Css.complexesOfSimples, texts, ofSimples, selsArgErrs]
  | .pseudoClass n (some ⟨cs, sp'⟩) sp :: ss =>
    simp only [Css.complexesOfSimples, Css.complexesOf, List.flatMap_append, texts_append, ofSimples,
      ofSimple, ofArgs, selsArgErrs, texts_complexes true cs, texts_simples ss]
  | .pseudoClass n none sp :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, ofArgs, selsArgErrs, texts_simples ss]
  | .nesting _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .type _ _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .id _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .class_ _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .attribute _ _ _ _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .pseudoElement _ _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .nth _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]
  | .percentage _ _ :: ss => simp [Css.complexesOfSimples, ofSimples, ofSimple, selsArgErrs, texts_simples ss]

end

/-! ## Nesting selectors -/

/-- The spans of the nesting selectors of a compound selector, without those in arguments. -/
def ownNest (ss : List CssSimpleSelector) : List Span :=
  ss.filterMap (fun | .nesting sp => some sp | _ => none)

/-- The spans of the nesting selectors of complex selectors, without those in arguments. -/
def nestOf (cs : List (CssComplexSelector × Bool)) : List Span :=
  cs.flatMap (fun (c, _) => c.relatives.flatMap (fun r => ownNest r.selectors))

theorem nestOf_append (a b : List (CssComplexSelector × Bool)) : nestOf (a ++ b) = nestOf a ++ nestOf b := by
  simp [nestOf]

mutual

theorem count_complexes (ia : Bool) (cs : List CssComplexSelector) :
    (nestOf (Css.complexesOfList ia cs)).length = cxsNestCount (ofComplexes cs) := by
  match cs with
  | [] => rfl
  | ⟨rs, sp⟩ :: cs =>
    have h : ∀ x l, nestOf (x :: l) = x.1.relatives.flatMap (fun r => ownNest r.selectors) ++ nestOf l := by
      intro x l; simp [nestOf]
    simp only [Css.complexesOfList, List.cons_append, h, nestOf_append, List.length_append, ofComplexes,
      cxsNestCount, count_complexes ia cs]
    have := count_relatives rs
    omega

theorem count_relatives (rs : List CssRelativeSelector) :
    (rs.flatMap (fun r => ownNest r.selectors)).length + (nestOf (Css.complexesOfRelatives rs)).length =
      relsNestCount (ofRelatives rs) := by
  match rs with
  | [] => rfl
  | ⟨c, ss, sp⟩ :: rs =>
    simp only [Css.complexesOfRelatives, List.flatMap_cons, nestOf_append, List.length_append, ofRelatives,
      relsNestCount]
    have h1 := count_relatives rs
    have h2 := count_simples ss
    omega

theorem count_simples (ss : List CssSimpleSelector) :
    (ownNest ss).length + (nestOf (Css.complexesOfSimples ss)).length = selsNestCount (ofSimples ss) := by
  match ss with
  | [] => simp [ownNest, Css.complexesOfSimples, nestOf, ofSimples, selsNestCount]
  | .pseudoClass n (some ⟨cs, sp'⟩) sp :: ss =>
    have h1 := count_simples ss
    have h2 := count_complexes true cs
    simp only [Css.complexesOfSimples, Css.complexesOf, nestOf_append, List.length_append, ofSimples,
      ofSimple, ofArgs, selsNestCount, Simple.nestCount]
    simp only [ownNest, List.filterMap_cons] at h1 ⊢
    omega
  | .pseudoClass n none sp :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, ofArgs, selsNestCount, Simple.nestCount]
  | .nesting _ :: ss =>
    have h1 := count_simples ss
    simp only [ownNest, List.filterMap_cons, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount,
      Simple.nestCount, List.length_cons] at h1 ⊢
    omega
  | .type _ _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]
  | .id _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]
  | .class_ _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]
  | .attribute _ _ _ _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]
  | .pseudoElement _ _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]
  | .nth _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]
  | .percentage _ _ :: ss =>
    have h1 := count_simples ss
    simp_all [ownNest, Css.complexesOfSimples, ofSimples, ofSimple, selsNestCount, Simple.nestCount]

end

theorem count_nestingSpans (l : CssSelectorList) :
    (Css.nestingSpans l).length = cxsNestCount (ofComplexes l.selectors) := by
  obtain ⟨cs, sp⟩ := l
  exact count_complexes false cs

theorem nest_nonempty (l : CssSelectorList) :
    (∃ sp, sp ∈ Css.nestingSpans l) ↔ 0 < cxsNestCount (ofComplexes l.selectors) := by
  rw [← count_nestingSpans, List.length_pos_iff_exists_mem]

/-- The span of the nesting selector that css.nesting.placement allows, as `ruleDiags` finds it. -/
def exemptSpan (l : CssSelectorList) : Option Span :=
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

theorem exempt_cases (l : CssSelectorList) :
    (exemptSpan l = none ∧ nestException (ofComplexes l.selectors) = false) ∨
    ∃ nsp, exemptSpan l = some nsp ∧ nsp ∈ Css.nestingSpans l ∧
      nestException (ofComplexes l.selectors) = true := by
  obtain ⟨cs, sp⟩ := l
  unfold exemptSpan
  match cs with
  | [] => exact .inl ⟨rfl, rfl⟩
  | _ :: _ :: _ => exact .inl ⟨rfl, by simp [ofComplexes_map, nestException]⟩
  | [⟨[], _⟩] => exact .inl ⟨rfl, rfl⟩
  | [⟨⟨cb, [], _⟩ :: _, _⟩] => exact .inl ⟨rfl, rfl⟩
  | [⟨⟨cb, _ :: _ :: _, _⟩ :: _, _⟩] =>
    refine .inl ⟨by simp, ?_⟩
    simp [ofComplexes, ofRelatives, ofSimples, nestException]
  | [⟨⟨cb, [s], sp1⟩ :: rs, sp2⟩] =>
    match s with
    | .pseudoClass n none _ => exact .inl ⟨by simp, by simp [ofComplexes, ofRelatives, ofSimples, ofSimple, ofArgs, nestException]⟩
    | .pseudoClass n (some ⟨as, sp3⟩) sp4 =>
      by_cases hn : n = "global"
      · subst hn
        match as with
        | [] => exact .inl ⟨rfl, rfl⟩
        | ⟨[], _⟩ :: _ => exact .inl ⟨rfl, rfl⟩
        | ⟨⟨_, [], _⟩ :: _, _⟩ :: _ => exact .inl ⟨rfl, rfl⟩
        | ⟨⟨cb', f :: fs, sp5⟩ :: rs', sp6⟩ :: as' =>
          cases f with
          | nesting nsp =>
            refine .inr ⟨nsp, rfl, ?_, rfl⟩
            simp [Css.nestingSpans, Css.complexesOf, Css.complexesOfList, Css.complexesOfRelatives,
              Css.complexesOfSimples]
          | _ => exact .inl ⟨rfl, rfl⟩
      · exact .inl ⟨by simp [hn], by simp [ofComplexes, ofRelatives, ofSimples, ofSimple, ofArgs, nestException, hn]⟩
    | .nesting _ => exact .inl ⟨rfl, rfl⟩
    | .type _ _ _ => exact .inl ⟨rfl, rfl⟩
    | .id _ _ => exact .inl ⟨rfl, rfl⟩
    | .class_ _ _ => exact .inl ⟨rfl, rfl⟩
    | .attribute _ _ _ _ _ => exact .inl ⟨rfl, rfl⟩
    | .pseudoElement _ _ _ => exact .inl ⟨rfl, rfl⟩
    | .nth _ _ => exact .inl ⟨rfl, rfl⟩
    | .percentage _ _ => exact .inl ⟨rfl, rfl⟩

theorem span_bne (a : Option Span) (b : Span) : (a != some b) = true ↔ a ≠ some b := by
  have h : ∀ x y : Span, (x == y) = true ↔ x = y := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    show (a == c && b == d) = true ↔ _
    simp
  cases a with
  | none => simp [bne]
  | some a =>
    rw [bne, Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr ((h a b).trans (by simp))

theorem exists_other {l : List Span} (hn : l.Nodup) {a : Span} (ha : a ∈ l) :
    (∃ b ∈ l, b ≠ a) ↔ 1 < l.length := by
  constructor
  · rintro ⟨b, hb, hne⟩
    match l, ha, hb with
    | [c], ha, hb => simp at ha hb; exact absurd (hb.trans ha.symm) hne
    | _ :: _ :: _, _, _ => simp
  · intro h
    match l, hn, ha, h with
    | c :: d :: l, hn, ha, _ =>
      by_cases hc : c = a
      · refine ⟨d, by simp, ?_⟩
        rintro rfl
        simp [hc] at hn
      · exact ⟨c, by simp, hc⟩

/-- `ruleDiags` finds a nesting selector other than the allowed one exactly when their number exceeds
    the exception of `ruleErrs`. -/
theorem nest_filter (l : CssSelectorList) (hd : (Css.nestingSpans l).Nodup) :
    (∃ sp, sp ∈ (Css.nestingSpans l).filter (fun nsp => exemptSpan l != some nsp)) ↔
      cxsNestCount (ofComplexes l.selectors) > (if nestException (ofComplexes l.selectors) then 1 else 0) := by
  rcases exempt_cases l with ⟨h1, h2⟩ | ⟨nsp, h1, h2, h3⟩
  · rw [h1, h2]; simp [span_bne, nest_nonempty]
  · rw [h1, h3, ← count_nestingSpans]
    simp only [List.mem_filter, span_bne, ne_eq, Option.some.injEq, ite_true]
    rw [gt_iff_lt, ← exists_other hd h2]
    exact exists_congr fun b => and_congr_right fun _ => ⟨fun h g => h g.symm, fun h g => h g.symm⟩

/-! ## The errors of a rule -/

theorem lone_of (c : CssComplexSelector) : Css.isLoneGlobal c = true ↔ Lone (ofCx c) := by
  obtain ⟨rs, sp⟩ := c
  unfold Css.isLoneGlobal Lone
  match rs with
  | [] => simp [ofCx, ofRelatives]
  | _ :: _ :: _ => simp [ofCx, ofRelatives_map]
  | [⟨cb, [], _⟩] => simp [ofCx, ofRelatives, ofSimples]
  | [⟨cb, _ :: _ :: _, _⟩] => simp [ofCx, ofRelatives, ofSimples]
  | [⟨cb, [s], _⟩] => simp [ofCx, ofRelatives, ofSimples, ← isBare_iff, isBare_of]

theorem loneBlock_of (l : CssSelectorList) :
    Css.isLoneGlobalBlock l = isLoneGlobal (ofComplexes l.selectors) := by
  rw [Bool.eq_iff_iff, loneBlock_iff, ofComplexes_map]
  unfold Css.isLoneGlobalBlock LoneBlock
  match l.selectors with
  | [] => simp
  | _ :: _ :: _ => simp
  | [c] => simp [lone_of]

theorem decl_of (block : List CssNode) :
    block.any (fun | .declaration _ => true | _ => false) = true ↔ ∃ p v, .decl p v ∈ ofNodes block := by
  induction block with
  | nil => simp [ofNodes]
  | cons n ns ih =>
    rw [List.any_cons, Bool.or_eq_true, ih, ofNodes]
    match n with
    | .declaration d =>
      simp only [ofNode, true_or, true_iff]
      exact ⟨_, _, List.mem_cons_self⟩
    | .rule ⟨_, _, _⟩ => simp [ofNode]
    | .atRule ⟨_, _, none, _⟩ => simp [ofNode]
    | .atRule ⟨_, _, some _, _⟩ => simp [ofNode]

theorem firstBare_of (r : CssRelativeSelector) :
    (∃ s k, r.selectors.zipIdx.find? (fun (s, _) => Css.isBareGlobal s) = some (s, k) ∧ k ≠ 0) ↔
      ∃ pre post, (ofRel r).sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ [] := by
  have hs : (ofRel r).sels = r.selectors.map ofSimple := ofSimples_map _
  have hb : ∀ s, Css.isBareGlobal s = true ↔ ofSimple s = .pc "global" none := by
    intro s; rw [← isBare_of, isBare_iff]
  rw [hs]
  rcases find_split Css.isBareGlobal r.selectors with ⟨-, h2⟩ | ⟨pre, g, post, h1, h2, h3, -⟩
  · rw [find_zipIdx_none _ _ _ h2]
    simp only [reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨p, q, h, _⟩
    obtain ⟨s, hs1, hs2⟩ := List.mem_map.mp (show Simple.pc "global" none ∈ r.selectors.map ofSimple by rw [h]; simp)
    have := h2 s hs1
    rw [(hb s).mpr hs2] at this; cases this
  · have hz := find_zipIdx Css.isBareGlobal pre g post 0 h2 h3
    rw [← h1] at hz
    rw [hz]
    have hno : Simple.pc "global" none ∉ pre.map ofSimple := by
      intro h
      obtain ⟨s, hs1, hs2⟩ := List.mem_map.mp h
      have := h3 s hs1
      rw [(hb s).mpr hs2] at this; cases this
    have hsplit : r.selectors.map ofSimple = pre.map ofSimple ++ .pc "global" none :: post.map ofSimple := by
      rw [h1]; simp [(hb g).mp h2]
    constructor
    · rintro ⟨s, k, h, hk⟩
      cases h
      refine ⟨_, _, hsplit, hno, ?_⟩
      intro h; simp at h; simp [h] at hk
    · rintro ⟨p, q, h, h4, h5⟩
      refine ⟨g, _, rfl, ?_⟩
      intro hk
      have : pre = [] := by simpa using hk
      subst this
      rw [hsplit] at h
      cases p with
      | nil => exact h5 rfl
      | cons a p => simp at h; exact h4 (by simp [h.1])

theorem comb_of (r : CssRelativeSelector) : (r.combinator.any (· != .descendant)) = true ↔
    ((ofRel r).comb = some .child ∨ (ofRel r).comb = some .next ∨ (ofRel r).comb = some .sub ∨
      (ofRel r).comb = some .column) := by
  obtain ⟨c, ss, sp⟩ := r
  cases c with
  | none => simp [ofRel]
  | some c => cases c <;> simp [ofRel, ofComb] <;> decide

theorem mem_texts_ite (x : String) (b : Prop) [Decidable b] (c : XCode) (sp : Span) :
    x ∈ texts (if b then [xdiag c sp] else []) ↔ x = text (.ext c) ∧ b := by
  rw [texts_ite]; exact mem_ite_singleton _ _ _

theorem shuffle {a b c d e : Prop} : (((a ∨ b) ∨ c) ∨ d) ∨ e ↔ a ∨ c ∨ d ∨ e ∨ b := by
  simp only [or_left_comm, or_comm]

/-- The diagnostics of `ruleDiags` for the relative selector `r` at index `k` of `c`
    (sec-style-early-errors-global-block). -/
def perRelative (hp : Bool) (l : CssSelectorList) (c : CssComplexSelector) (r : CssRelativeSelector)
    (k : Nat) : List XDiagnostic :=
  (if Css.startsGlobalBlock r && r.selectors.length > 1 && k == 0 && !hp then
      [xdiag .css_global_block_invalid_modifier_start r.span] else []) ++
    (match r.selectors.zipIdx.find? (fun (s, _) => Css.isBareGlobal s) with
     | some (_, k) => if k != 0 then [xdiag .css_global_block_invalid_modifier r.span] else []
     | none => []) ++
    (if Css.startsGlobalBlock r && (r.combinator.any (· != .descendant)) then
      [xdiag .css_global_block_invalid_combinator r.span] else []) ++
    (if Css.isLoneGlobal c && l.selectors.length > 1 then
      [xdiag .css_global_block_invalid_list r.span] else [])

/-- The diagnostics of `ruleDiags` for leading combinators (css.selector.leading-combinator). -/
def leadDiags (hp : Bool) (l : CssSelectorList) : List XDiagnostic :=
  if hp then [] else l.selectors.filterMap (fun c => match c.relatives.head? with
    | some r => if r.combinator.isSome then some (xdiag .css_selector_invalid r.span) else none
    | none => none)

/-- The diagnostics of `ruleDiags` for nesting selectors (css.nesting.placement). -/
def nestDiags (hp : Bool) (l : CssSelectorList) : List XDiagnostic :=
  if hp then [] else ((Css.nestingSpans l).filter (fun nsp => exemptSpan l != some nsp)).map
    (xdiag .css_nesting_selector_invalid_placement)

theorem ruleDiags_parts (hp plt : Bool) (l : CssSelectorList) (block : List CssNode) (sp : Span) :
    Css.ruleDiags hp plt l block sp =
      (l.selectors.flatMap fun c => c.relatives.zipIdx.flatMap fun p => perRelative hp l c p.1 p.2) ++
      (if Css.isGlobalBlockRule l && l.selectors.any (fun c => !c.relatives.any Css.startsGlobalBlock) then
        [xdiag .css_global_block_invalid_list l.span] else []) ++
      (if Css.isLoneGlobalBlock l && block.any (fun | .declaration _ => true | _ => false) then
        [xdiag .css_global_block_invalid_declaration sp] else []) ++
      (if plt then (Css.nestingSpans l).map (xdiag .css_global_block_invalid_modifier_start) else []) ++
      nestDiags hp l ++ leadDiags hp l ++
      (Css.complexesOf false l).flatMap (fun (c, a) => Css.complexDiags c a) := rfl

/-- The codes that `ruleDiags` gives for one relative selector. -/
theorem mem_perRelative (x : String) (hp : Bool) (l : CssSelectorList) (block : List CssNode)
    (c : CssComplexSelector) (r : CssRelativeSelector) (k : Nat) (hr : r ∈ c.relatives) :
    (x ∈ texts (perRelative hp l c r k) ∨
      (x = "css_global_block_invalid_declaration" ∧ Lone (ofCx c) ∧ l.selectors.length = 1 ∧
        ∃ p v, .decl p v ∈ ofNodes block)) ↔
    x ∈ bareGlobalErrs hp (ofComplexes l.selectors) (ofNodes block) (ofCx c) k (ofRel r) := by
  have hr' : ofRel r ∈ (ofCx c).rels := by
    show ofRel r ∈ ofRelatives c.relatives
    rw [ofRelatives_map]; exact List.mem_map_of_mem hr
  have hlen : (ofComplexes l.selectors).length = l.selectors.length := by simp [ofComplexes_map]
  have hlen' : (ofRel r).sels.length = r.selectors.length := by simp [ofRel, ofSimples_map]
  have hm : x ∈ texts (match r.selectors.zipIdx.find? (fun (s, _) => Css.isBareGlobal s) with
       | some (_, k) => if k != 0 then [xdiag .css_global_block_invalid_modifier r.span] else []
       | none => []) ↔ x = "css_global_block_invalid_modifier" ∧
      ∃ pre post, (ofRel r).sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ [] := by
    rw [← firstBare_of]
    cases r.selectors.zipIdx.find? (fun (s, _) => Css.isBareGlobal s) with
    | none => simp [texts]
    | some p =>
      obtain ⟨s, k⟩ := p
      simp only [mem_texts_ite, bne_iff_ne, text]
      refine and_congr_right fun _ => ⟨fun h => ⟨s, k, rfl, h⟩, ?_⟩
      rintro ⟨_, _, h, h'⟩
      cases h; exact h'
  rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr']
  unfold perRelative
  simp only [texts_append, List.mem_append, hm, mem_texts_ite, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true', comb_of, lone_of, ← starts_of, starts_iff, hlen, hlen', text, gt_iff_lt, and_assoc]
  exact shuffle

theorem mem_texts_map (x : String) (l : List Span) (c : XCode) :
    x ∈ texts (l.map (xdiag c)) ↔ x = text (.ext c) ∧ ∃ sp, sp ∈ l := by
  simp only [texts, List.map_map, List.mem_map, Function.comp, xdiag]
  constructor
  · rintro ⟨sp, h, rfl⟩; exact ⟨rfl, sp, h⟩
  · rintro ⟨rfl, sp, h⟩; exact ⟨sp, h, rfl⟩

/-- Whether a rule inside the rules `up` has a parent rule that is a lone global block without a parent
    rule (css.global-block.nested-modifier-start). -/
def parentLone : List (List Cx) → Bool
  | [p] => isLoneGlobal p
  | _ => false

theorem own_split (x : String) (hp ia : Bool) (c : Cx) : x ∈ cxOwnErrs hp ia c ↔
    x ∈ cxOwnErrs true ia c ∨ (x = "css_selector_invalid" ∧ ia = false ∧ hp = false ∧
      ∃ r rs, c.rels = r :: rs ∧ r.comb ≠ none) := by
  rw [mem_cxOwnErrs, mem_cxOwnErrs]
  simp only [Bool.true_eq_false, false_and, and_false, or_false, or_assoc]

/-- The codes of `ruleDiags` are those of `ruleErrs`, for a rule inside the rules `up`. Only
    css.nesting.placement needs the spans of the nesting selectors to be distinct. -/
theorem mem_ruleDiags (x : String) (up : List (List Cx)) (l : CssSelectorList) (block : List CssNode)
    (sp : Span) (hd : x = "css_nesting_selector_invalid_placement" → (Css.nestingSpans l).Nodup) :
    x ∈ texts (Css.ruleDiags (!up.isEmpty) (parentLone up) l block sp) ↔
      x ∈ ruleErrs (parentInfo up) (ofComplexes l.selectors) (ofNodes block) := by
  -- the parts of the two definitions
  have hcx : x ∈ texts ((Css.complexesOf false l).flatMap (fun (c, a) => Css.complexDiags c a)) ↔
      (∃ c ∈ ofComplexes l.selectors, x ∈ cxOwnErrs true false c) ∨
      ∃ c, ArgOf (ofComplexes l.selectors) c ∧ x ∈ cxOwnErrs true true c := by
    obtain ⟨cs, sp⟩ := l
    show x ∈ texts ((Css.complexesOfList false cs).flatMap _) ↔ _
    rw [texts_complexes false cs, mem_cxsErrs]
  have hlead : x ∈ texts (leadDiags (!up.isEmpty) l) ↔
      x = "css_selector_invalid" ∧ (!up.isEmpty) = false ∧
        ∃ c ∈ ofComplexes l.selectors, ∃ r rs, c.rels = r :: rs ∧ r.comb ≠ none := by
    unfold leadDiags
    cases hu : (!up.isEmpty) with
    | true => simp [texts]
    | false =>
      simp only [Bool.false_eq_true, ite_false, texts, List.mem_map, List.mem_filterMap, true_and, ofComplexes_map]
      constructor
      · rintro ⟨d, ⟨c, hc, h⟩, rfl⟩
        obtain ⟨rs, spc⟩ := c
        cases rs with
        | nil => simp at h
        | cons r rs =>
          simp only [List.head?_cons] at h
          split at h
          · rename_i hs
            cases h
            refine ⟨rfl, _, ⟨_, hc, rfl⟩, ofRel r, ofRelatives rs, by simp [ofCx, ofRelatives_map], ?_⟩
            obtain ⟨cb, ss, spr⟩ := r
            cases cb with
            | none => simp at hs
            | some cb => simp [ofRel]
          · cases h
      · rintro ⟨rfl, _, ⟨c, hc, rfl⟩, r', rs', h1, h2⟩
        obtain ⟨rs, spc⟩ := c
        cases rs with
        | nil => simp [ofCx, ofRelatives] at h1
        | cons r rs =>
          have hr : r' = ofRel r := by
            rw [ofCx, ofRelatives_map] at h1; simp at h1; exact h1.1.symm
          have hs : r.combinator.isSome = true := by
            obtain ⟨cb, ss, spr⟩ := r
            cases cb with
            | none => simp [hr, ofRel] at h2
            | some cb => rfl
          exact ⟨xdiag .css_selector_invalid r.span, ⟨_, hc, by simp [hs]⟩, rfl⟩
  have hnest : x ∈ texts (nestDiags (!up.isEmpty) l) ↔
      x = "css_nesting_selector_invalid_placement" ∧ up = [] ∧
        ∃ p, NestAt (ofComplexes l.selectors) p ∧ ¬ Allowed (ofComplexes l.selectors) p := by
    unfold nestDiags
    cases up with
    | cons p up => simp [texts]
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, mem_texts_map, true_and]
      refine and_congr_right fun h => ?_
      rw [nest_filter l (hd h), nesting_iff]
  have hstart : x ∈ texts (if parentLone up then
        (Css.nestingSpans l).map (xdiag .css_global_block_invalid_modifier_start) else []) ↔
      x = "css_global_block_invalid_modifier_start" ∧ (∃ parent, up = [parent] ∧ LoneBlock parent) ∧
        ∃ p, NestAt (ofComplexes l.selectors) p := by
    have hl : parentLone up = true ↔ ∃ parent, up = [parent] ∧ LoneBlock parent := by
      match up with
      | [] => simp [parentLone]
      | [p] => simp [parentLone, loneBlock_iff]
      | _ :: _ :: _ => simp [parentLone]
    split
    · rename_i h
      rw [mem_texts_map, nest_nonempty, cxsNest_pos]
      simp [hl.mp h, text]
    · rename_i h
      simp only [texts, List.map_nil, List.not_mem_nil, false_iff]
      exact fun h' => h (hl.mpr h'.2.1)
  have hmix : (Css.isGlobalBlockRule l && l.selectors.any (fun c => !c.relatives.any Css.startsGlobalBlock)) = true ↔
      (∃ c ∈ ofComplexes l.selectors, ∃ r ∈ c.rels, Starts r) ∧
        ∃ c ∈ ofComplexes l.selectors, ∀ r ∈ c.rels, ¬ Starts r := by
    have hrel : ∀ c : CssComplexSelector, c.relatives.any Css.startsGlobalBlock = true ↔
        ∃ r ∈ (ofCx c).rels, Starts r := by
      intro c
      show _ ↔ ∃ r ∈ ofRelatives c.relatives, Starts r
      simp only [ofRelatives_map, List.any_eq_true, List.mem_map, ← starts_iff]
      constructor
      · rintro ⟨r, hr, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, by rw [starts_of]; exact h⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨r, hr, by rw [← starts_of]; exact h⟩
    have hneg : ∀ c : CssComplexSelector, (!c.relatives.any Css.startsGlobalBlock) = true ↔
        ∀ r ∈ (ofCx c).rels, ¬ Starts r := by
      intro c
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hrel]
      constructor
      · intro h r hr hs; exact h ⟨r, hr, hs⟩
      · rintro h ⟨r, hr, hs⟩; exact h r hr hs
    simp only [Css.isGlobalBlockRule, Bool.and_eq_true, List.any_eq_true (l := l.selectors), hneg, ofComplexes_map,
      List.mem_map]
    refine and_congr ?_ ?_
    · constructor
      · rintro ⟨c, hc, h⟩; exact ⟨_, ⟨c, hc, rfl⟩, (hrel c).mp h⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩; exact ⟨c, hc, (hrel c).mpr h⟩
    · constructor
      · rintro ⟨c, hc, h⟩; exact ⟨_, ⟨c, hc, rfl⟩, h⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩; exact ⟨c, hc, h⟩
  have hdecl : (Css.isLoneGlobalBlock l && block.any (fun | .declaration _ => true | _ => false)) = true ↔
      ∃ c ∈ l.selectors, ∃ (k : Nat) (r : CssRelativeSelector), c.relatives[k]? = some r ∧ Lone (ofCx c) ∧
        l.selectors.length = 1 ∧ ∃ p v, .decl p v ∈ ofNodes block := by
    rw [Bool.and_eq_true, decl_of]
    constructor
    · rintro ⟨h, hd⟩
      unfold Css.isLoneGlobalBlock at h
      split at h
      · rename_i c hc
        have hl := (lone_of c).mp h
        obtain ⟨r, hr⟩ := lone_rel hl
        have hr : r ∈ c.relatives.map ofRel := by rw [← ofRelatives_map]; exact hr
        obtain ⟨r, hr, -⟩ := List.mem_map.mp hr
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
        exact ⟨c, by simp [hc], k, r, hk, hl, by simp [hc], hd⟩
      · cases h
    · rintro ⟨c, hc, k, r, -, hl, h1, hd⟩
      refine ⟨?_, hd⟩
      obtain ⟨c', h2⟩ := List.length_eq_one_iff.mp h1
      have : c = c' := by simpa [h2] using hc
      subst this
      unfold Css.isLoneGlobalBlock
      rw [h2]
      exact (lone_of c).mpr hl
  have hbare : (∃ c ∈ ofComplexes l.selectors, ∃ k r, c.rels[k]? = some r ∧
        x ∈ bareGlobalErrs (!up.isEmpty) (ofComplexes l.selectors) (ofNodes block) c k r) ↔
      ∃ c ∈ l.selectors, ∃ (k : Nat) (r : CssRelativeSelector), c.relatives[k]? = some r ∧
        x ∈ bareGlobalErrs (!up.isEmpty) (ofComplexes l.selectors) (ofNodes block) (ofCx c) k (ofRel r) := by
    rw [ofComplexes_map]
    constructor
    · rintro ⟨_, hc', k, r, hk, h⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have hk : (ofRelatives c.relatives)[k]? = some r := hk
      rw [ofRelatives_map, List.getElem?_map] at hk
      cases hk' : c.relatives[k]? with
      | none => simp [hk'] at hk
      | some r' => simp [hk'] at hk; subst hk; exact ⟨c, hc, k, r', hk', h⟩
    · rintro ⟨c, hc, k, r, hk, h⟩
      refine ⟨_, List.mem_map_of_mem hc, k, ofRel r, ?_, h⟩
      show (ofRelatives c.relatives)[k]? = _
      rw [ofRelatives_map, List.getElem?_map, hk]; rfl
  rw [mem_ruleErrs, hbare]
  rw [ruleDiags_parts]
  simp only [texts_append, List.mem_append]
  rw [hcx, hlead, hstart, hnest, mem_texts_ite, hmix, mem_texts_ite, hdecl]
  simp only [texts_flatMap, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  have hper : ∀ (c : CssComplexSelector) (k : Nat) (r : CssRelativeSelector), c.relatives[k]? = some r →
      _ := fun c k r hk => mem_perRelative x (!up.isEmpty) l block c r k (List.mem_of_getElem? hk)
  have hown1 : (∃ c ∈ ofComplexes l.selectors, x ∈ cxOwnErrs (!up.isEmpty) false c) ↔
      (∃ c ∈ ofComplexes l.selectors, x ∈ cxOwnErrs true false c) ∨
      (x = "css_selector_invalid" ∧ (!up.isEmpty) = false ∧
        ∃ c ∈ ofComplexes l.selectors, ∃ r rs, c.rels = r :: rs ∧ r.comb ≠ none) := by
    constructor
    · rintro ⟨c, hc, h⟩
      rcases (own_split x _ _ c).mp h with h | ⟨h1, _, h2, h3⟩
      · exact .inl ⟨c, hc, h⟩
      · exact .inr ⟨h1, h2, c, hc, h3⟩
    · rintro (⟨c, hc, h⟩ | ⟨h1, h2, c, hc, h3⟩)
      · exact ⟨c, hc, (own_split x _ _ c).mpr (.inl h)⟩
      · exact ⟨c, hc, (own_split x _ _ c).mpr (.inr ⟨h1, rfl, h2, h3⟩)⟩
  have hown2 : (∃ c, ArgOf (ofComplexes l.selectors) c ∧ x ∈ cxOwnErrs (!up.isEmpty) true c) ↔
      ∃ c, ArgOf (ofComplexes l.selectors) c ∧ x ∈ cxOwnErrs true true c := by
    refine exists_congr fun c => and_congr_right fun _ => ?_
    rw [own_split]; simp
  rw [hown1, hown2]
  constructor
  · rintro ((((((⟨c, hc, r, k, hk, h⟩ | h) | ⟨h, c, hc, k, r, hk, h'⟩) | h) | h) | h) | (h | h))
    · exact .inr (.inr (.inl ⟨c, hc, k, r, hk, (hper c k r hk).mp (.inl h)⟩))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inl ⟨c, hc, k, r, hk, (hper c k r hk).mp (.inr ⟨h, h'⟩)⟩))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
  · rintro ((h | h) | h | ⟨c, hc, k, r, hk, h⟩ | h | h | h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
    · rcases (hper c k r hk).mpr h with h | ⟨h, h'⟩
      · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨c, hc, r, k, hk, h⟩)))))
      · exact .inl (.inl (.inl (.inl (.inr ⟨h, c, hc, k, r, hk, h'⟩))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inl (.inl (.inr h)))

/-! ## Style sheets -/

mutual

/-- The nesting selectors of each rule have different spans (css.nesting.placement). -/
def distinctNodes : List CssNode → Bool
  | [] => true
  | n :: ns => distinctNode n && distinctNodes ns

/-- `distinctNodes` for one item (css.nesting.placement). -/
def distinctNode : CssNode → Bool
  | .rule ⟨l, block, _⟩ => decide (Css.nestingSpans l).Nodup && distinctNodes block
  | .atRule ⟨_, _, some block, _⟩ => distinctNodes block
  | .atRule ⟨_, _, none, _⟩ => true
  | .declaration _ => true

end

/-- The nesting selectors of each rule of the style sheet have different spans
    (css.nesting.placement). -/
def distinctNesting (s : StyleSheet) : Bool := distinctNodes s.children

theorem parentLone_cons (sel : List Cx) (up : List (List Cx)) :
    parentLone (sel :: up) = (isLoneGlobal sel && !(!up.isEmpty)) := by
  cases up <;> simp [parentLone]

mutual

theorem mem_nodesDiags (x : String) (up : List (List Cx)) (ns : List CssNode)
    (hd : x = "css_nesting_selector_invalid_placement" → distinctNodes ns = true) :
    x ∈ texts (Css.nodesDiags (!up.isEmpty) (parentLone up) ns) ↔ x ∈ itemsErrs (parentInfo up) (ofNodes ns) := by
  match ns with
  | [] => simp [Css.nodesDiags, ofNodes, itemsErrs, texts]
  | .rule ⟨l, block, sp⟩ :: ns =>
    have hd1 : x = "css_nesting_selector_invalid_placement" → ((Css.nestingSpans l).Nodup ∧
        distinctNodes block = true) ∧ distinctNodes ns = true := by
      intro h; simpa [distinctNodes, distinctNode] using hd h
    have h1 := mem_ruleDiags x up l block sp (fun h => (hd1 h).1.1)
    have h2 := mem_nodesDiags x (ofComplexes l.selectors :: up) block (fun h => (hd1 h).1.2)
    have h3 := mem_nodesDiags x up ns (fun h => (hd1 h).2)
    rw [parentLone_cons, ← loneBlock_of] at h2
    simp only [Css.nodesDiags, Css.nodeDiags, texts_append, List.mem_append, ofNodes, ofNode, itemsErrs,
      parentInfo_cons, h1, h3]
    exact or_congr (or_congr Iff.rfl h2) Iff.rfl
  | .atRule ⟨n, p, some block, sp⟩ :: ns =>
    have hd1 : x = "css_nesting_selector_invalid_placement" →
        distinctNodes block = true ∧ distinctNodes ns = true := by
      intro h; simpa [distinctNodes, distinctNode] using hd h
    simp only [Css.nodesDiags, Css.nodeDiags, texts_append, List.mem_append, ofNodes, ofNode, itemsErrs,
      mem_nodesDiags x up block (fun h => (hd1 h).1), mem_nodesDiags x up ns (fun h => (hd1 h).2)]
  | .atRule ⟨n, p, none, sp⟩ :: ns =>
    have hd1 : x = "css_nesting_selector_invalid_placement" → distinctNodes ns = true := by
      intro h; simpa [distinctNodes, distinctNode] using hd h
    simp only [Css.nodesDiags, Css.nodeDiags, List.nil_append, ofNodes, ofNode, itemsErrs,
      mem_nodesDiags x up ns hd1]
  | .declaration d :: ns =>
    have hd1 : x = "css_nesting_selector_invalid_placement" → distinctNodes ns = true := by
      intro h; simpa [distinctNodes, distinctNode] using hd h
    simp only [Css.nodesDiags, Css.nodeDiags, List.nil_append, ofNodes, ofNode, itemsErrs,
      mem_nodesDiags x up ns hd1]

end

/-- The static semantics reports the code `c` for the style sheet `s` (sec-style-early-errors-list). -/
def Reports (s : StyleSheet) (c : XCode) : Prop := ∃ sp, xdiag c sp ∈ Css.sheetDiags s

/-- **The two models of the early errors agree** (sec-style-early-errors-list): `sheetDiags` reports a
    code for a style sheet if and only if `sheetErrors` gives it for the style sheet of the analysis.
    For css.nesting.placement, the nesting selectors of a rule must have different spans. -/
theorem reports_iff (s : StyleSheet) (c : XCode) (hc : text (.ext c) ≠ "")
    (hd : c = .css_nesting_selector_invalid_placement → distinctNesting s = true) :
    Reports s c ↔ text (.ext c) ∈ sheetErrors (ofSheet s) := by
  have hinj : ∀ d : AnyCode, text d = text (.ext c) → d = .ext c := by
    intro d h
    unfold text at h hc
    split at h <;> split at h <;> first | rfl | (exfalso; revert h; decide) | (exfalso; exact hc h.symm) | skip
    all_goals first | (rename_i h1 _; cases h1; rfl) | (rename_i h1; cases h1; rfl) | (exfalso; simp_all)
  have h := mem_nodesDiags (text (.ext c)) [] s.children (fun h => hd (by
    have := hinj (.ext .css_nesting_selector_invalid_placement) h.symm; cases this; rfl))
  refine Iff.trans ?_ h
  show _ ↔ text (.ext c) ∈ (Css.sheetDiags s).map (fun d => text d.code)
  rw [List.mem_map]
  constructor
  · rintro ⟨sp, h⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨d, sp⟩, h1, h2⟩
    have := hinj d h2
    subst this
    exact ⟨sp, h1⟩

/-! ## The requirements, for `sheetDiags` -/

section
variable (s : StyleSheet)

/-- `modifier_start` for the static semantics (css.global-block.modifier-start,
    css.global-block.nested-modifier-start). -/
theorem reports_modifier_start : Reports s .css_global_block_invalid_modifier_start ↔
    ModifierStart (ofSheet s) ∨ NestedStart (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (modifier_start _)

/-- `modifier` for the static semantics (css.global-block.modifier). -/
theorem reports_modifier : Reports s .css_global_block_invalid_modifier ↔ Modifier (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (modifier _)

/-- `block_combinator` for the static semantics (css.global-block.combinator). -/
theorem reports_combinator : Reports s .css_global_block_invalid_combinator ↔ BlockCombinator (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (block_combinator _)

/-- `block_list` for the static semantics (css.global-block.list, css.global-block.list-mixed). -/
theorem reports_list : Reports s .css_global_block_invalid_list ↔
    LoneInList (ofSheet s) ∨ MixedList (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (block_list _)

/-- `lone_declaration` for the static semantics (css.global-block.declaration). -/
theorem reports_declaration : Reports s .css_global_block_invalid_declaration ↔ LoneDeclaration (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (lone_declaration _)

/-- `block_placement` for the static semantics (css.global-block.placement). -/
theorem reports_block_placement : Reports s .css_global_block_invalid_placement ↔ BlockPlacement (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (block_placement _)

/-- `global_placement` for the static semantics (css.global.placement). -/
theorem reports_global_placement : Reports s .css_global_invalid_placement ↔ GlobalPlacement (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (global_placement _)

/-- `global_selector_list` for the static semantics (css.global.selector-list). -/
theorem reports_selector_list : Reports s .css_global_invalid_selector_list ↔ TypeNotFirst (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (global_selector_list _)

/-- `type_after` for the static semantics (css.global.type-after). -/
theorem reports_type_after : Reports s .css_type_selector_invalid_placement ↔ TypeAfter (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (type_after _)

/-- `global_selector` for the static semantics (css.global.selector). -/
theorem reports_selector : Reports s .css_global_invalid_selector ↔ SeveralArguments (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (global_selector _)

/-- `nesting_placement` for the static semantics (css.nesting.placement), for a style sheet whose
    nesting selectors have different spans within each rule. -/
theorem reports_nesting (hd : distinctNesting s = true) :
    Reports s .css_nesting_selector_invalid_placement ↔ NestingPlacement (ofSheet s) :=
  (reports_iff s _ (by decide) (fun _ => hd)).trans (nesting_placement _)

/-- `leading_combinator` for the static semantics (css.selector.leading-combinator). -/
theorem reports_leading : Reports s .css_selector_invalid ↔ LeadingCombinator (ofSheet s) :=
  (reports_iff s _ (by decide) (by simp)).trans (leading_combinator _)

end

end SvelteStyle.Pkg17Styling03
