/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: the hypotheses of `if_syntax`,
  `each_syntax`, `key_syntax` and `await_syntax` hold for concrete source texts, on both sides of
  the requirements, at the component root and inside a block and a list item. The external
  nonterminals are those of the small language of `Pkg09ControlFlow01Examples.lean`: `a` is the only
  expression and the only pattern.
-/
import SvelteSyntax.Pkg09ControlFlow03Theorems
import SvelteSyntax.Pkg09ControlFlow01Examples

namespace SvelteSyntax.Pkg09ControlFlow03.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (Level Enter BlockTag ElementKind syntaxErrorBlk exprPart tagExpr kKey)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src exX exA runOf exD)

variable {S : Array Nat} {t j : Nat} {Γ : Env} {n : BlockName}

/-- A result of Match, computed. -/
def runs (S : Array Nat) (e : Expr) (i : Nat) (Γ : Env) : Option (Option (Nat × Env)) :=
  (interp grammar S (exX S) 90 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)

theorem matchOf {e : Expr} {i : Nat} {r : Option (Nat × Env)} (h : runs S e i Γ = some r) :
    Match grammar S (exX S) e i Γ r := by
  unfold runs at h
  cases hi : interp grammar S (exX S) 90 e i Γ with
  | none => rw [hi] at h; cases h
  | some r' =>
    rw [hi] at h
    cases r' with
    | none => cases h; exact interp_sound_match hi
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

theorem textOf (h : runs S (.ref n.nt) t Γ = some (some (j, Γ))) : n.Text S (exX S) Γ t j :=
  ((nt_iff (exA S) n).mp (matchOf h)).2

theorem noText (h : runs S (.ref n.nt) t Γ = some none) : ∀ j, ¬ n.Text S (exX S) Γ t j := by
  intro j hj
  cases ((nt_iff (Γ' := Γ) (exA S) n).mpr ⟨rfl, hj⟩).det (matchOf h)

theorem startsOf (h : S[t]? = some 123 ∧ litAt S false (Pkg10TemplateTags01.cps n.word)
    (skipWsFrom S S.size (t + 1)) = true) : Starts S n t :=
  ⟨h.1, _, runOf rfl, (Pkg10TemplateTags01.litAt_iff _ _).mp h.2⟩

/-- Whether the source text is accepted. -/
def Accepted (s : String) : Prop := syntaxErrorBlk (src s) (exX (src s)) none exD = none

/-- A block at the start of the component. -/
theorem wholeOf {s : String} (n : BlockName) (h : runs (src s) (.ref n.nt) 0 [] = some (some ((src s).size, []))) :
    Accepted s := by
  have hj := accepts (exA (src s)) n .root (textOf h)
  exact (hj.rest rfl none exD).mpr ((hj.goes.reached rfl).2.2.end_accepted (exA (src s)).sound)

theorem badOf {s : String} (n : BlockName) (hs : (src s)[0]? = some 123 ∧ litAt (src s) false
      (Pkg10TemplateTags01.cps n.word) (skipWsFrom (src s) (src s).size 1) = true)
    (h : runs (src s) (.ref n.nt) 0 [] = some none) : ¬ Accepted s :=
  rejects (exA (src s)) n .root (startsOf hs) (noText h) none exD

/-- if.syntax: every clause, with white space -/
example : Accepted "{ #if a }b{:else\n if a}{:else if a }{:else }a{/if }" := wholeOf .if_ (by decide +kernel)
/-- if.syntax: something other than `}` after the expression -/
example : ¬ Accepted "{#if a a}{/if}" := badOf .if_ (by decide +kernel) (by decide +kernel)
/-- if.syntax: a clause after `{:else}` -/
example : ¬ Accepted "{#if a}{:else}{:else if a}{/if}" := badOf .if_ (by decide +kernel) (by decide +kernel)

/-- each.syntax: context, index, key and else clause -/
example : Accepted "{#each a as a, b (a)}b{:else}{/each}" := wholeOf .each (by decide +kernel)
/-- each.syntax: an index without a context -/
example : Accepted "{#each a,b}{/each}" := wholeOf .each (by decide +kernel)
/-- each.syntax: the key before the index -/
example : ¬ Accepted "{#each a as a (a), b}{/each}" := badOf .each (by decide +kernel) (by decide +kernel)

/-- key.syntax -/
example : Accepted "{#key a}b{/key}" := wholeOf .key (by decide +kernel)
example : ¬ Accepted "{#key a}b{:else}{/key}" := badOf .key (by decide +kernel) (by decide +kernel)

/-- await.syntax: the clauses in both orders, and in the opening tag -/
example : Accepted "{#await a}b{:catch a}{:then}{/await}" := wholeOf .await (by decide +kernel)
example : Accepted "{#await a then }b{:catch a}{/await}" := wholeOf .await (by decide +kernel)
/-- await.syntax: white space before the `}` of a clause without a value -/
example : ¬ Accepted "{#await a}{:then }{/await}" := badOf .await (by decide +kernel) (by decide +kernel)

/-! ## Inside other constructs -/

/-- The source text of the examples below: a block in a list item in a key block. -/
def deep : String := "{#key a}<li>{#if a}b{/if}</li>{/key}"
def deepBad : String := "{#key a}<li>{#if a b}b{/if}</li>{/key}"

/-- After `{#key a}<li>`, the content of the list item is being read. -/
theorem insideOf {s : String}
    (h : runs (src s) (.ref NT.ComponentRawTextStart) 0 [] = some none ∧
      runs (src s) (tagExpr kKey (exprPart .expression) (.lit [125] false)) 0 [] = some (some (8, [])) ∧
      (src s)[8]? = some 60 ∧ litAt (src s) false [60, 33, 45, 45] 8 = false ∧
      runs (src s) (.ref NT.RegularElementComponentName) 9 [] = some none)
    (h' : runs (src s) (.seq (Pkg09ControlFlow01.famName 0) (.ref NT.ElementNameEnd)) 9 [] = some (some (12, [])) ∧
      runs (src s) (.ref NT.ElementName) 9 [] = some (some (11, [])) ∧
      runs (src s) (.ref NT.StartTag) 11 ((0, slice (src s) 9 11) :: []) = some (some (11, (0, slice (src s) 9 11) :: [])) ∧
      (src s)[11]? = some 62) :
    Inside (src s) (exX (src s)) (.fam 0) ((0, slice (src s) 9 11) :: []) 12 12 12 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7, h8, h9⟩ := h'
  have hk : Inside (src s) (exX (src s)) .key [] 8 8 8 := .block .root (matchOf h1) .key (matchOf h2)
  exact .element (j := 8) (n := 11) (a := 11) hk trivial h3 h4 (.fam (matchOf h5) (matchOf h6)) (matchOf h7) (matchOf h8) h9

/-- if.syntax inside a list item in a key block: the block is accepted as a node. -/
example : ∃ j, Accepts (src deep) (exX (src deep)) .if_ (.fam 0) ((0, slice (src deep) 9 11) :: []) 12 12 j :=
  ⟨25, (if_syntax (exA _) (insideOf (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel))).1 25 (textOf (n := .if_) (by decide +kernel))⟩

/-- if.syntax inside a list item in a key block: the source text is rejected. -/
example : ¬ Accepted deepBad :=
  (if_syntax (exA _) (insideOf (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel))).2 (startsOf (t := 12) (by decide +kernel)) (noText (n := .if_) (by decide +kernel)) none exD

/-- After `{#key a}<li>`, with what the list item and the key block still need. -/
theorem withinOf {s : String}
    (h : runs (src s) (.ref NT.ComponentRawTextStart) 0 [] = some none ∧
      runs (src s) (tagExpr kKey (exprPart .expression) (.lit [125] false)) 0 [] = some (some (8, [])) ∧
      (src s)[8]? = some 60 ∧ litAt (src s) false [60, 33, 45, 45] 8 = false ∧
      runs (src s) (.ref NT.RegularElementComponentName) 9 [] = some none)
    (h' : runs (src s) (.seq (Pkg09ControlFlow01.famName 0) (.ref NT.ElementNameEnd)) 9 [] = some (some (12, [])) ∧
      runs (src s) (.ref NT.ElementName) 9 [] = some (some (11, [])) ∧
      runs (src s) (.ref NT.StartTag) 11 ((0, slice (src s) 9 11) :: []) = some (some (11, (0, slice (src s) 9 11) :: [])) ∧
      (src s)[11]? = some 62) :
    Within (src s) (exX (src s)) (.fam 0) ((0, slice (src s) 9 11) :: []) 12 12 12
      (After (src s) (exX (src s)) .key [] (After (src s) (exX (src s)) .root [] fun _ k => k = (src s).size)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7, h8, h9⟩ := h'
  exact .element (j := 8) (n := 11) (a := 11) (.block .root (matchOf h1) .key (matchOf h2)) trivial h3 h4
    (.fam (matchOf h5) (matchOf h6)) (matchOf h7) (matchOf h8) h9

/-- if.syntax inside a list item in a key block: after the block, `</li>` ends the list item, `{/key}` the
    key block, and the source text ends, so it is accepted (`Accepts.whole`). -/
example : Accepted deep := by
  have hi := withinOf (s := deep) (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  have ha := (if_syntax (exA _) hi.inside).1 25 (textOf (n := .if_) (by decide +kernel))
  refine (ha.whole _ hi none exD).mpr ⟨25, 30, matchOf (by decide +kernel), ⟨25, rfl, matchOf (by decide +kernel)⟩, .inr ⟨by simp, ?_⟩⟩
  refine ⟨30, 36, matchOf (by decide +kernel), ⟨30, rfl, matchOf (by decide +kernel)⟩, .inr ⟨by simp, ?_⟩⟩
  exact ⟨36, 36, matchOf (by decide +kernel), rfl, by decide +kernel⟩

/-- ... without the end of the key block. -/
def deepOpen : String := "{#key a}<li>{#if a}b{/if}</li>"

/-- The same block in a list item without the end of the key block: the rest does not complete the
    constructs, and the source text is rejected. -/
example : ¬ RestOf (src deepOpen) (exX (src deepOpen)) (.fam 0) [(0, [108, 105])] (After (src deepOpen) (exX (src deepOpen)) .key []
    (After (src deepOpen) (exX (src deepOpen)) .root [] fun _ k => k = (src deepOpen).size)) 25 := by
  have hs : slice (src deepOpen) 9 11 = [108, 105] := by decide +kernel
  have hi := withinOf (s := deepOpen) (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  rw [hs] at hi
  intro h
  exact absurd (((if_syntax (exA _) hi.inside).1 25 (textOf (n := .if_) (by decide +kernel))).whole _ hi none exD |>.mpr h)
    (rejects (exA _) .key .root (startsOf (by decide +kernel)) (noText (n := .key) (by decide +kernel)) none exD)

/-- `accepted_blocks`: the hypothesis that the source text is accepted holds. -/
example : ∃ j, EachText (src "{#each a}{/each}") (exX (src "{#each a}{/each}")) [] 0 j :=
  let ⟨j, h, _⟩ := accepted_blocks (exA _) .each .root (startsOf (by decide +kernel))
    (wholeOf (s := "{#each a}{/each}") .each (by decide +kernel))
  ⟨j, h⟩

end SvelteSyntax.Pkg09ControlFlow03.Examples
