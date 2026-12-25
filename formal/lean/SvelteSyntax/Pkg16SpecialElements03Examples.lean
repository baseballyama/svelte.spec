/-
  Annex D.4 (SvelteSyntax), work package 16-special-elements-03: the hypotheses of the theorems hold
  for concrete source texts, on both sides of the requirements, at the component root and in a list item
  in a key block. The external nonterminals are those of `Pkg09ControlFlow01Examples.lean`.
-/
import SvelteSyntax.Pkg16SpecialElements03Theorems
import SvelteSyntax.Pkg09ControlFlow03Examples

namespace SvelteSyntax.Pkg16SpecialElements03.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Full
open SvelteSyntax.Pkg02Markup02 (Occurs Mode)
open SvelteSyntax.Pkg02Markup03 (TagAt)
open SvelteSyntax.Pkg15Components01 (EndTagAt endName syntaxErrorCmp syntaxErrorCmp_none_iff isNameEnd NameStop)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src exX exA runOf exD)
open SvelteSyntax.Pkg09ControlFlow03 (Inside Within RestOf)
open SvelteSyntax.Pkg09ControlFlow03.Examples (runs matchOf insideOf)

variable {n : Name}

/-- Whether the grammar matches the source text. -/
def Accepted (s : String) : Prop := syntaxErrorCmp (src s) (exX (src s)) none exD = none

theorem textOf {s : String} {t j : Nat} (h : runs (src s) (.ref n.nt) t [] = some (some (j, []))) :
    SpecialText (src s) (exX (src s)) [] n.word t j := ((nt_iff n).mp (matchOf h)).2

/-- A source text that is one special element. -/
theorem wholeOf {s : String} (n : Name) (h : runs (src s) (.ref n.nt) 0 [] = some (some ((src s).size, [])))
    (hc : runs (src s) (.ref NT.Component) (src s).size [] = some (some ((src s).size, []))) : Accepted s :=
  ((accepts (exA (src s)) .root (textOf h)).whole _ .root none exD).mpr ⟨_, _, matchOf hc, rfl, rfl⟩

/-- svelte-head.syntax -/
example : Accepted "<svelte:head/>" := wholeOf .head (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:head>b</svelte:head \n>" := wholeOf .head (by decide +kernel) (by decide +kernel)
/-- svelte-element.syntax -/
example : Accepted "<svelte:window />" := wholeOf .window (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:document></svelte:document>" := wholeOf .document (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:body />" := wholeOf .body (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:element a>b</svelte:element>" := wholeOf .element (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:boundary><p>b</svelte:boundary>" := wholeOf .boundary (by decide +kernel) (by decide +kernel)
/-- svelte-element.legacy-syntax -/
example : Accepted "<svelte:component a />" := wholeOf .component (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:self>b</svelte:self>" := wholeOf .self (by decide +kernel) (by decide +kernel)
example : Accepted "<svelte:fragment></svelte:fragment >" := wholeOf .fragment (by decide +kernel) (by decide +kernel)

/-! ## Other end tags -/

theorem tagOf {S : Array Nat} {t : Nat} (n : Name) (h1 : S[t]? = some 60) (h2 : litAt S false n.word (t + 1) = true)
    (h3 : (S[t + 1 + n.word.length]?.all isNameEnd) = true) : TagAt S t n.word :=
  ⟨h1, by cases n <;> decide, h2, word_chars n, fun c hc => by rw [hc] at h3; exact h3⟩

theorem otherOf {s : String} (n : Name) (m e : Nat) (hx : (src s)[0]? = some 60 ∧ litAt (src s) false n.word 1 = true ∧
      ((src s)[0 + 1 + n.word.length]?.all isNameEnd) = true)
    (h1 : runs (src s) (.ref NT.StartTag) (0 + 1 + n.word.length) [(0, n.word)] = some (some (m, [(0, n.word)])))
    (h2 : (src s)[m]? = some 62) (h3 : runs (src s) (.ref NT.Fragment) (m + 1) [(0, n.word)] = some (some (e, [(0, n.word)])))
    (h4 : (src s)[e]? = some 60 ∧ (src s)[e + 1]? = some 47 ∧ endName (src s) e ≠ n.word) : ¬ Accepted s :=
  (special_syntax (exA (src s)) n .root (tagOf n hx.1 hx.2.1 hx.2.2)).otherEnd m e (matchOf h1) h2 (matchOf h3) h4.1 h4.2.1 h4.2.2 none exD

/-- svelte-head.syntax: another case, a longer and a shorter name -/
example : ¬ Accepted "<svelte:head>b</svelte:Head>" := otherOf .head 12 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)
example : ¬ Accepted "<svelte:head></svelte:header>" := otherOf .head 12 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)
example : ¬ Accepted "<svelte:body></svelte:bod>" := otherOf .body 12 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

/-! ## In other constructs -/

/-- svelte-boundary.syntax-self-closing, in a list item in a key block: accepted as a node, with no
    children in the abstract syntax. -/
def deep : String := "{#key a}<li><svelte:boundary a /></li>{/key}"

example : ∃ T hk e, node ⟨src deep, false, [], fun _ => []⟩ T hk = .element e ∧ e.form = .special .boundary ∧
    e.span = ⟨12, 33⟩ ∧ e.children = [] := by
  have hx := insideOf (s := deep) (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  have hs : slice (src deep) 9 11 = [108, 105] := by decide +kernel
  rw [hs] at hx
  have x := tagOf (S := src deep) (t := 12) .boundary (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨-, T, -, hk, e, h1, h2, h3, -, h4, -⟩ := (boundary_self_closing (X := exX (src deep))
    (C := ⟨src deep, false, [], fun _ => []⟩) (exA (src deep))).1 (m := 31) hx x (matchOf (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact ⟨T, hk, e, h1, h2, h3, h4⟩

/-- Whether a node is a `svelte:boundary` element. -/
def isBoundary : Node → Bool
  | .element e => match e.form with
    | .special .boundary => true
    | _ => false
  | _ => false

theorem boundary_of {n : Node} (h : isBoundary n = true) : ∃ e, n = .element e ∧ e.form = .special .boundary := by
  unfold isBoundary at h
  split at h
  · rename_i e
    split at h
    · rename_i hf; exact ⟨e, rfl, hf⟩
    · cases h
  · cases h

/-- The abstract syntax of a source text with a self-closing boundary in it exists, and the boundary
    occurs in it: the hypotheses of the second part of `boundary_self_closing`. -/
example : ∃ c e, construct ⟨src "<svelte:boundary/>", false, [], fun _ => []⟩ (exX (src "<svelte:boundary/>")) = some c ∧
    Occurs c .fragment (.element e) ∧ e.form = .special .boundary := by
  have h : ((construct ⟨src "<svelte:boundary/>", false, [], fun _ => []⟩ (exX (src "<svelte:boundary/>"))).map fun c =>
      c.fragment.map isBoundary) = some [true] := by decide +kernel
  cases hc : construct ⟨src "<svelte:boundary/>", false, [], fun _ => []⟩ (exX (src "<svelte:boundary/>")) with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    match hf : c.fragment, h with
    | n :: l, h =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨e, rfl, he⟩ := boundary_of h.1
      exact ⟨c, e, rfl, .template (by rw [hf]; exact List.mem_cons_self ..), he⟩

end SvelteSyntax.Pkg16SpecialElements03.Examples
