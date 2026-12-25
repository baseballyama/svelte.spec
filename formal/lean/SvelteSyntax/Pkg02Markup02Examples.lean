/-
  Annex D.4 (SvelteSyntax), work package 02-markup-02: the hypotheses of the theorems of
  `Pkg02Markup02.lean` and `Pkg02Markup02Build.lean` can be satisfied, and the examples of the text of
  sec-character-references.
-/
import SvelteSyntax.Pkg02Markup02Build
import SvelteSyntax.Parse

namespace SvelteSyntax.Pkg02Markup02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

/-- A part of the named character reference table (sec-decodecharacterreferences): `&amp;`, `&amp`,
    `&nbsp;`, `&not`, `&not;`, `&notin;`, `&NotEqualTilde;` and `&NewLine;`. -/
def someRefs : NamedRefs :=
  [("amp;", [38]), ("amp", [38]), ("nbsp;", [0xA0]), ("not", [0xAC]), ("not;", [0xAC]),
   ("notin;", [0x2209]), ("NotEqualTilde;", [0x2242, 0x338]), ("NewLine;", [10])].map
    fun e => (stringToCps e.1, e.2)

/-- `tableOk` holds for these names; the generator checks it for the whole table. -/
theorem someRefs_ok : tableOk someRefs = true := by decide +kernel

/-- The examples of text.charref.named. -/
example (a : Bool) (post : List Nat) :
    decodeCharRefs someRefs a (38 :: (stringToCps "amp;" ++ post)) =
        38 :: decodeCharRefs someRefs a post ∧
    decodeCharRefs someRefs a (38 :: (stringToCps "nbsp;" ++ post)) =
        0xA0 :: decodeCharRefs someRefs a post ∧
    decodeCharRefs someRefs a (38 :: (stringToCps "NotEqualTilde;" ++ post)) =
        0x2242 :: 0x338 :: decodeCharRefs someRefs a post :=
  ⟨decode_named (repl := [38]) someRefs_ok (name := stringToCps "amp;") (by decide) (by decide) a post,
   decode_named (repl := [0xA0]) someRefs_ok (name := stringToCps "nbsp;") (by decide) (by decide) a post,
   decode_named (repl := [0x2242, 0x338]) someRefs_ok (name := stringToCps "NotEqualTilde;")
     (by decide) (by decide) a post⟩

/-- `&ampx` in text (text.charref.named-without-semicolon) and in an attribute value
    (text.charref.attribute-without-semicolon), and `&amp=` in an attribute value. -/
example : decodeCharRefs someRefs false (38 :: (stringToCps "amp" ++ stringToCps "x")) = [38, 120] ∧
    decodeCharRefs someRefs true (38 :: (stringToCps "amp" ++ 120 :: [])) =
      stringToCps "&ampx" ∧
    decodeCharRefs someRefs true (38 :: (stringToCps "amp" ++ 61 :: [])) = stringToCps "&amp=" := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decode_legacy someRefs_ok (repl := [38]) (by decide) _ (by decide +kernel),
      decodeCharRefs_noAmp _ _ _ (by decide)]
    decide
  · rw [decode_attr_kept someRefs_ok (repl := [38]) (by decide) (by decide) _ (.inr (.inl (by decide))),
      decodeCharRefs_noAmp _ _ _ (by decide)]
    · decide
    · rintro e he ⟨-, p, hp, -⟩
      have : ∀ e ∈ someRefs, e.1 <+: stringToCps "ampx" → e.1.length ≤ 3 := by decide +kernel
      exact this e he ⟨p, hp.symm⟩
  · rw [decode_attr_equals someRefs_ok (repl := [38]) (by decide) (by decide) (.inl rfl)]
    simp only [decodeCharRefs]; decide

/-- A name that is not in the table is kept, and `&#` and `&#x` without digits are
    (text.charref.unknown). -/
example (a : Bool) : decodeCharRefs someRefs a (stringToCps "&foo;") = stringToCps "&foo;" ∧
    decodeCharRefs someRefs a (stringToCps "&#;") = stringToCps "&#;" ∧
    decodeCharRefs someRefs a (stringToCps "&#x;") = stringToCps "&#x;" := by
  refine ⟨?_, ?_, ?_⟩
  · refine (decode_unknown_name someRefs a (stringToCps "foo;") (by decide) (by decide +kernel)).trans ?_
    rw [decodeCharRefs_noAmp _ _ _ (by decide)]; decide
  · refine (decode_unknown_numeric someRefs a [59] (by intro c h; cases h; decide)
      (by intro x c tl h; cases h)).trans ?_
    rw [decodeCharRefs_noAmp _ _ _ (by decide)]; decide
  · refine (decode_unknown_hex someRefs a (.inl rfl) [59] (by intro c h; cases h; decide)).trans ?_
    rw [decodeCharRefs_noAmp _ _ _ (by decide)]; decide

/-- `&#128;` is U+20AC (text.charref.windows-1252). -/
example (a : Bool) (post : List Nat) : decodeCharRefs someRefs a (38 :: 35 :: ([49, 50, 56] ++ 59 :: post)) =
    0x20AC :: decodeCharRefs someRefs a post := by
  obtain ⟨w, hw, h, -⟩ := decode_1252 someRefs a (59 :: post) (n := 128) (by decide) (by decide)
  cases hw
  exact h [49, 50, 56] (by decide) (by decide) (by intro c h; cases h; decide)

/-! ## A component -/

/-- A component with a `textarea` that has an expression, a text-only attribute, a comment and a
    nested style element. -/
def sample : String :=
  "<i a=\"&amp;\">&amp<!--&amp;--></i><textarea>&ampx{1}</textarea><i><style>&amp;</style></i>"

/-- The inputs of the construction for `sample`. -/
def sampleCtx : Ctx := { S := (stringToCps sample).toArray, ts := false, refs := someRefs, topLevel := fun _ => [] }

/-- The answers of the external nonterminals for `sample`: the expression `1`. -/
def sampleExt : Ext := tableExt sampleCtx.S [{ external := .expression, start := 49, stop := some 50 }]

/-- The values of the texts of a fragment and of its elements, for the check below. -/
def textsOf : List Node → List (List String)
  | ns => ns.map fun
    | .element e => e.children.filterMap fun
      | .text t => some t.data
      | .comment c => some c.data
      | .element e => some (e.children.filterMap (fun | .text t => some t.data | _ => none)).toString
      | _ => none
    | _ => []

-- `sample` is matched (the hypothesis of the theorems about components); its `textarea` has an
-- expression tag (the hypothesis of `textarea_decoded`); the data are those of the requirements
#guard ((construct sampleCtx sampleExt).map fun c => c.fragment.any fun
  | .element e => isTextarea e && e.children.any isExprTag
  | _ => false) == some true
#guard ((construct sampleCtx sampleExt).map (textsOf ·.fragment)) ==
  some [["&", "&amp;"], ["&ampx"], ["[&amp;]"]]

end SvelteSyntax.Pkg02Markup02
