/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the examples of notation.ws.in-tags and
  notation.ws.optional, evaluated by the kernel on the definitions that the command runs, and
  source texts and answers that satisfy the hypotheses of `in_tags`, `line_terminators`,
  `same_meaning` and `optional_same`.
-/
import SvelteSyntax.Pkg00Front03Command

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

/-- The source text of a string (sec-source-text-encoding). -/
def src (s : String) : Array Nat := (stringToCps s).toArray

/-- Pieces that are the same in both texts (notation.ws.in-tags). -/
def cs (s : String) : List Seg := (stringToCps s).map .c

/-- A replaced run (notation.ws.in-tags). -/
def ws (a b : List Nat) : List Seg := [.w a b]

/-- The inputs of a construction without external answers (sec-annex-d-core-syntax-oracle). -/
def ctx (S : Array Nat) : Ctx := { S, ts := false, refs := [], topLevel := fun _ => [] }

/-- External nonterminals that never match (sec-external-nonterminals). -/
def noExt : Ext := fun _ _ => none

/-- Two source texts without external nonterminals satisfy the hypotheses of `in_tags` about the
    inputs (sec-external-nonterminals-conventions). -/
theorem noExt_inputs (S₁ S₂ : Array Nat) : Inputs (ctx S₁) noExt (ctx S₂) noExt where
  ts := rfl
  refs := rfl
  ext₁ := fun _ _ _ h => by cases h
  ext₂ := fun _ _ _ h => by cases h
  topLevel := fun _ _ _ => rfl
  snippet₁ := fun _ _ h => by cases h
  snippet₂ := fun _ _ h => by cases h

/-- `<p class="a">x</p >` and `<p　class="a">x</p　>` (U+3000), the example of
    notation.ws.in-tags. -/
def exampleSegs : List Seg :=
  cs "<p" ++ ws [0x20] [0x3000] ++ cs "class=\"a\">x</p" ++ ws [0x20] [0x3000] ++ cs ">"

/-- **The example of notation.ws.in-tags** satisfies every hypothesis of `in_tags`:
    `<p　class="a">x</p　>` is the same component as `<p class="a">x</p >`. -/
theorem example_in_tags :
    SameUpToWs (src "<p class=\"a\">x</p >") noExt (src "<p　class=\"a\">x</p　>") noExt ∧
      ∃ c₁ c₂, construct (ctx (src "<p class=\"a\">x</p >")) noExt = some c₁ ∧
        construct (ctx (src "<p　class=\"a\">x</p　>")) noExt = some c₂ ∧ erase c₁ = erase c₂ := by
  have h1 : src "<p class=\"a\">x</p >" = srcL exampleSegs := by decide +kernel
  have h2 : src "<p　class=\"a\">x</p　>" = srcR exampleSegs := by decide +kernel
  exact certified_sound (segs := exampleSegs) (by decide +kernel) h1 h2 (noExt_inputs _ _)

/-- Every white space code point of the table (sec-white-space) in the places that
    notation.ws.in-tags names: before an attribute, around `=`, before `>` and `/>` of a start tag
    and before the `>` of an end tag. -/
theorem example_every_kind : [0x9, 0xA, 0xB, 0xC, 0xD, 0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002,
    0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F,
    0x3000, 0xFEFF].all (fun c => certified
      (cs "<p" ++ ws [0x20] [c] ++ cs "a" ++ ws [0x20] [c] ++ cs "=" ++ ws [0x20] [c] ++ cs "\"b\"" ++
        ws [0x20] [c] ++ cs ">x</p" ++ ws [0x20] [c] ++ cs "><br" ++ ws [0x20] [c] ++ cs "/>")
      noExt noExt) = true := by decide +kernel

/-- `<p⏎⏎>` for `<p >` (notation.ws.line-terminators-in-tags). -/
def lineSegs : List Seg := cs "<br" ++ ws [0x20] [0xD, 0xA] ++ cs ">"

/-- A start tag that spans two lines satisfies every hypothesis of `line_terminators`
    (notation.ws.line-terminators-in-tags). -/
theorem example_line_terminators :
    SameUpToWs (srcL lineSegs) noExt (srcR lineSegs) noExt := by
  have only : ∀ {pre a b post}, lineSegs = pre ++ .w a b :: post →
      (pre, a, b, post) = (cs "<br", [0x20], [0xD, 0xA], cs ">") := by
    intro pre a b post h
    have h1 := mem_runsOf (pre := []) h
    have h2 : runsOf [] lineSegs = [(cs "<br", [0x20], [0xD, 0xA], cs ">")] := by decide +kernel
    rw [h2] at h1
    simpa using h1
  have hc : cs "<br" = [.c 60, .c 98, .c 114] := by decide +kernel
  have hg : cs ">" = [.c 62] := by decide +kernel
  obtain ⟨Γ, ts, h, hr⟩ : ∃ Γ ts, MatchT visible (srcL lineSegs) noExt (.ref goal) 0 []
      (some ((srcL lineSegs).size, Γ, ts)) ∧ coveredBy lineSegs (runsL ts) = true := by
    have h : certified lineSegs noExt noExt = true := by decide +kernel
    simp only [certified, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · rename_i rs hw
      unfold wsRuns at hw
      split at hw
      · rename_i j Γ ts hi
        split at hw
        · rename_i hj; cases hw; subst hj; exact ⟨Γ, ts, interp_sound hi, h⟩
        · cases hw
      · cases hw
    · cases h
  refine (line_terminators (segs := lineSegs) (C₁ := ctx (srcL lineSegs)) (C₂ := ctx (srcR lineSegs))
    ?_ ?_ ?_ ?_ rfl rfl (fun x pre post _ => .inl ⟨rfl, rfl⟩) (noExt_inputs _ _) h
    (coveredBy_sound hr)).1
  · intro pre a b post hp
    cases only hp
    refine ⟨by simp, by simp [WhiteSpace.space], ⟨0xD, by simp, .inr (.inl rfl)⟩, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inl rfl)
  · intro pre a b post hp
    cases only hp
    refine .inr ⟨62, [], hg, fun h => ?_⟩
    have := (inRanges_iff 62).mpr h
    revert this; decide
  · intro pre a b post p m hp hpre _
    cases only hp
    have : (Seg.c 47) ∈ cs "<br" := by rw [hpre]; simp
    rw [hc] at this; simp at this
  · intro pre a b post hp ⟨p, q, hq⟩
    cases only hp
    have := congrArg List.length hq
    rw [hc] at this
    simp [styleOpen] at this
    omega

/-- The answers of `@Expression` at one place (sec-external-expression). -/
def exprAt (i j : Nat) : Ext := fun x k => if x = .expression ∧ k = i then some j else none

/-- **The examples of notation.ws.optional**: `{#if x}` and `{#if  x  }` are the same tag, and so
    are `{/if}` and `{ /if }`. The white space before `}`, `/if` is absent in one text and present
    in the other. -/
theorem example_optional :
    SameUpToWs (src "{#if x}a{/if}") (exprAt 5 6) (src "{#if  x  }a{ /if }") (exprAt 6 7) :=
  sameSkeleton_sound (by decide +kernel)

/-- The inputs of `example_optional` satisfy the hypotheses of `same_meaning`
    (sec-external-nonterminals-conventions), with an external nonterminal that matches. -/
theorem example_optional_meaning :
    ∃ c₁ c₂, construct (ctx (src "{#if x}a{/if}")) (exprAt 5 6) = some c₁ ∧
      construct (ctx (src "{#if  x  }a{ /if }")) (exprAt 6 7) = some c₂ ∧ erase c₁ = erase c₂ := by
  have sound : ∀ {S : Array Nat} {i : Nat}, i + 1 ≤ S.size →
      ExtSound External.mayBeEmpty S (exprAt i (i + 1)) := by
    intro S i h x k j hx
    unfold exprAt at hx
    split at hx
    · rename_i hc; cases hx; omega
    · cases hx
  have snip : ∀ {i j a b : Nat}, exprAt i j .snippetParameters a ≠ some b := by
    intro i j a b; simp [exprAt]
  exact same_meaning (C₁ := ctx _) (C₂ := ctx _)
    { ts := rfl, refs := rfl, ext₁ := sound (by decide +kernel), ext₂ := sound (by decide +kernel),
      topLevel := fun _ _ _ => rfl, snippet₁ := fun _ _ h => absurd h snip,
      snippet₂ := fun _ _ h => absurd h snip } example_optional

/-- The type parameters `<T>` of a snippet end inside the match of `@SnippetParameters`
    (sec-externalsnippetparameters step 2): the hypotheses `snippet₁` and `snippet₂` of `Inputs`
    hold for `<T>(x)`. -/
theorem example_snippet : (src "<T>(x)")[0]? = some 60 ∧ angleClose (src "<T>(x)") 0 < 6 := by
  decide +kernel

/-- White space of another kind in an attribute value or in text is not matched by `_`
    (notation.ws.in-tags: "between the parts of a tag"): the skeletons differ. -/
theorem example_not_ws :
    sameSkeleton (src "<p>a b</p>") noExt (src "<p>a　b</p>") noExt = false ∧
      sameSkeleton (src "<p a=\"b c\">x</p>") noExt (src "<p a=\"b　c\">x</p>") noExt = false := by
  decide +kernel

/-- White space may not be removed where it separates two tokens (sec-white-space-syntax): `<p a b>`
    has two attributes and `<p ab>` one, although each production that uses `_` there allows it to
    be empty. -/
theorem example_joined : sameSkeleton (src "<p a b>x</p>") noExt (src "<p ab>x</p>") noExt = false := by
  decide +kernel

end SvelteSyntax.Pkg00Front03
