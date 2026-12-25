/-
  Annex D.4 (SvelteSyntax), work package 02-markup-04: the hypotheses of the theorems of
  `Pkg02Markup04*.lean` hold for concrete source texts (sec-attributes-syntax, sec-attribute-values,
  sec-element-classification).

  The external nonterminals are those of the small language of `Pkg09ControlFlow01Examples`, in which `a`
  is the only expression, with the uppercase ASCII letters.
-/
import SvelteSyntax.Pkg02Markup04
import SvelteSyntax.Pkg02Markup03Examples
import SvelteSyntax.Pkg13Transitions02Examples

namespace SvelteSyntax.Pkg02Markup04.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg02Markup02 (Occurs)
open SvelteSyntax.Pkg02Markup03 (TagAt Opens tagS nowhere)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src runOf oneOf)
open SvelteSyntax.Pkg13Transitions02.Examples (run_of runB)
open SvelteSyntax.Pkg14ElementDirectives02 (startOf componentOf)
open SvelteSyntax.Errors (isAsciiLetter)
open SvelteSyntax.Pkg15Components01 (isNameEnd Letters)
open SvelteSyntax.Pkg15Components01.Examples (cmX cmA cmL cmMatch)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run NameChar Agrees Braced ValueEnd exprOf Tag)

def ctx (s : String) : Ctx := { S := src s, ts := false, refs := [], topLevel := fun _ => [] }

/-- The properties of the code points of the small language: ASCII letters and digits. -/
def ascii : Props where
  upper c := 65 ≤ c && c ≤ 90
  start := isAsciiLetter
  part c := isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95

/-- `Props.Ok` holds for them. -/
theorem ascii_ok : ascii.Ok := by
  have key : ∀ c, isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95 → isNameEnd c = false := by
    intro c h
    have h1 : c < 128 := by
      rcases h with h | h | h
      · simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
      · omega
      · omega
    have h2 : ∀ c < 128, isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95 → isNameEnd c = false := by decide +kernel
    exact h2 c h1 h
  refine ⟨fun c h => ?_, fun c h => ⟨key c (.inl h), fun _ => h⟩, fun c h => ?_⟩
  · have h : 65 ≤ c ∧ c ≤ 90 := by simpa [ascii] using h
    refine ⟨key c (.inl ?_), fun _ => h⟩
    simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have h : isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95 := by simpa [ascii, or_assoc] using h
    exact ⟨key c h, fun _ => h⟩

/-- `Unicode` holds for the small language, for every source text. -/
theorem ascii_unicode (S : Array Nat) : Unicode ascii S (cmX S) := by
  have key : ∀ (f : Nat → Bool) q, oneOf S f q = if (S[q]?.map f).getD false then some (q + 1) else none := by
    intro f q; unfold oneOf; cases S[q]? <;> rfl
  exact ⟨fun q => key _ q, fun q => key _ q, fun q => key _ q⟩

theorem sound (S : Array Nat) : ExtSound External.mayBeEmpty S (cmX S) := (cmA S).sound

theorem ident {s : String} {a b : Nat} (h : ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.Identifier) a []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (b, []))) :
    IdentAt (ctx s).S (cmX (src s)) a b := cmMatch h

/-- A longest run of code points of a name, computed. -/
theorem name_of {S : Array Nat} {i j : Nat} (h : runB (fun c => !inRanges c Pkg91AnnexBLegacy01.nameRanges) S i j = true) : Run NameChar S i j :=
  run_of (fun c => by rw [Bool.not_eq_true', Pkg91AnnexBLegacy01.nameRanges_iff]) h

theorem chars {Q : Nat → Prop} {i j : Nat} (h : ∀ k < j, i ≤ k → Q k) : ∀ k, i ≤ k → k < j → Q k := fun k h1 h2 => h k h2 h1

/-- No directive prefix is at `i`, computed. -/
theorem no_dir {S : Array Nat} {i : Nat} (h : (dirTable.all fun p => !litAt S false p.1 i) = true) : ¬ DirectiveAt S i := by
  rintro ⟨p, hp, hl⟩
  have := List.all_eq_true.mp h p hp
  rw [hl] at this; cases this

/-! ## A whole component -/

/-- Attributes without white space between them, comments, a shorthand, a spread attribute, and white space
    around `=`. -/
def text : String := "<C a=\"1\"b=''{a}{ ...a }//x\n/*y*/c = {a} />"

/-- The items of the start tag of `text`. -/
def items : List AttrItem :=
  [.attribute (attributeFor (ctx text) 3 4 8 (.chunks .double [.text ((ctx text).str 6 7) ((ctx text).decoded true 6 7) ⟨6, 7⟩])),
   .attribute (attributeFor (ctx text) 8 9 12 (.chunks .single [.text "" "" ⟨11, 11⟩])),
   .attribute (shorthandFor (ctx text) 12 13 14 15),
   .spread (exprOf (ctx text) 20 21) ⟨15, 23⟩,
   .attribute (attributeFor (ctx text) 32 33 39 (.expression (exprOf (ctx text) 37 38) false ⟨36, 39⟩))]

theorem one_tag : OneTag (ctx text) (cmX (src text)) .component 40 := by
  refine ⟨⟨fun o c h => ?_, fun x o r h => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · match o, h with
    | 0, h => cases h; decide +kernel
    | 1, h => cases h; decide +kernel
    | 2, h => cases h; decide +kernel
    | o + 3, h =>
      have h1 : ¬ o + 3 < 3 := by omega
      have h' : (if o + 3 < 3 then some ([60, 67, 32] : List Nat)[o + 3]?
        else if o + 3 = 3 ∧ false = true then some none else none) = some c := h
      rw [ite_eq_right h1, ite_eq_right (by simp)] at h'; cases h'
  · have h' : (if o = 1 ∧ x = .unicodeUppercaseLetter then some (some 2)
        else if o = 2 ∧ x = .unicodeIDContinue then some none else none) = some r := h
    split at h'
    · rename_i g; obtain ⟨rfl, rfl⟩ := g; cases h'; decide +kernel
    · split at h'
      · rename_i g; obtain ⟨rfl, rfl⟩ := g; cases h'; decide +kernel
      · cases h'

theorem quoted_item : ItemText (ctx text) (cmX (src text)) 3 8
    (.attribute (attributeFor (ctx text) 3 4 8 (.chunks .double [.text ((ctx text).str 6 7) ((ctx text).decoded true 6 7) ⟨6, 7⟩]))) :=
  .plain (n := 4) (w := 4) (no_dir (by decide +kernel)) (by decide +kernel) (by decide) (name_of (by decide +kernel)) (runOf (by decide +kernel))
    (.value (u := 5) (by decide +kernel) (runOf (by decide +kernel)) (quoted_text (q := .double) (by decide) (by decide) (by decide +kernel)
      (chars fun k h1 h2 => by
        have : k = 6 := by omega
        subst this; exact ⟨49, by decide +kernel, by decide, by decide⟩) (by decide +kernel)))

theorem empty_item : ItemText (ctx text) (cmX (src text)) 8 12
    (.attribute (attributeFor (ctx text) 8 9 12 (.chunks .single [.text "" "" ⟨11, 11⟩]))) :=
  .plain (n := 9) (w := 9) (no_dir (by decide +kernel)) (by decide +kernel) (by decide) (name_of (by decide +kernel)) (runOf (by decide +kernel))
    (.value (u := 10) (by decide +kernel) (runOf (by decide +kernel)) (.quoted (q := .single) (t := 11) (cs := []) (by decide) (by decide +kernel) .nil
      (by decide +kernel) rfl))

theorem shorthand_item : ItemText (ctx text) (cmX (src text)) 12 15 (.attribute (shorthandFor (ctx text) 12 13 14 15)) :=
  .shorthand (e := 14) (by decide +kernel) (runOf (by decide +kernel)) (ident (by decide +kernel)) (runOf (by decide +kernel)) (by decide +kernel) rfl

theorem spread_item : ItemText (ctx text) (cmX (src text)) 15 23 (.spread (exprOf (ctx text) 20 21) ⟨15, 23⟩) :=
  .spread (a := 17) (e := 22) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel) (runOf (by decide +kernel))
    (by decide +kernel) rfl

theorem line_comment : CommentText (src text) 23 26 :=
  .line (by decide +kernel) (by decide +kernel) ⟨by decide, chars fun k h1 h2 => by
    have : k = 25 := by omega
    subst this; exact ⟨120, by decide +kernel, by decide⟩, by
    rintro ⟨c, hc, hn⟩
    have : (src text)[26]? = some 10 := by decide +kernel
    rw [this] at hc; cases hc; exact hn rfl⟩

theorem block_comment : CommentText (src text) 27 32 :=
  .block (t := 30) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (chars (by decide +kernel)) rfl

theorem expression_value : ValueAt (ctx text) (cmX (src text)) 36 39 (.expression (exprOf (ctx text) 37 38) false ⟨36, 39⟩) :=
  .unquoted (cs := [_]) (by decide +kernel) (by decide +kernel) (by decide)
    (.expression (x := 37) (y := 38) ⟨by decide +kernel, runOf (by decide +kernel), by decide +kernel, 38, runOf (by decide +kernel), by decide +kernel, rfl⟩ .nil)
    (.inr (.inr ⟨32, by decide +kernel, .inl .space⟩))

theorem last_items : TagItems (ctx text) (cmX (src text)) 40 32 [.attribute (attributeFor (ctx text) 32 33 39 (.expression (exprOf (ctx text) 37 38) false ⟨36, 39⟩))] :=
  .item (runOf (by decide +kernel)) (.plain (n := 33) (w := 34) (no_dir (by decide +kernel)) (by decide +kernel) (by decide) (name_of (by decide +kernel))
      (runOf (by decide +kernel)) (.value (by decide +kernel) (runOf (by decide +kernel)) expression_value))
    (.done (runOf (by decide +kernel)) (.inr ⟨by decide +kernel, by decide +kernel⟩))

/-- `TagItems` holds for a start tag with comments (attr.syntax.comments, `comments`). -/
theorem from_spread : TagItems (ctx text) (cmX (src text)) 40 15 (items.drop 3) :=
  .item (runOf (by decide +kernel)) spread_item (.comment (runOf (by decide +kernel)) line_comment (.comment (runOf (by decide +kernel)) block_comment last_items))

/-- attr.syntax.separator: the hypotheses of `separator` hold for `a="1"` and `b=''`; `text` is accepted
    (`tag_component`), with these five items. -/
theorem accepted : construct (ctx text) (cmX (src text)) = some (componentOf (ctx text) .component 40 items) :=
  separator (rest := items.drop 2) (sound _) (cmL _) one_tag (runOf (by decide +kernel)) quoted_item (.inl (by decide +kernel)) empty_item
    (.item (runOf (by decide +kernel)) shorthand_item from_spread)

/-- `comments`: the comments between `{ ...a }` and `c` change nothing. -/
example : TagItems (ctx text) (cmX (src text)) 40 23 (items.drop 4) ↔ TagItems (ctx text) (cmX (src text)) 40 32 (items.drop 4) :=
  (comments (i := 23) (runOf (by decide +kernel)) line_comment).trans (comments (i := 27) (runOf (by decide +kernel)) block_comment)

/-- The construction, run: what `accepted` says. -/
example : ((construct (ctx text) (cmX (src text))).map fun c => c.fragment) =
    some (componentOf (ctx text) .component 40 items).fragment := by rw [accepted]; rfl

/-! ## The theorems on every element -/

/-- The element of `text`. -/
theorem occurs : ∃ e, e.attributes = items ∧ e.span.start = 0 ∧ e.form = .component ∧
    Occurs (componentOf (ctx text) .component 40 items) .fragment (.element e) :=
  ⟨Pkg14ElementDirectives02.elementOf .component 40 items, rfl, rfl, rfl, .template (List.mem_singleton.mpr rfl)⟩

/-- markup.classify.component-capitalized: the hypotheses of `capitalized` hold for the element of `text`. -/
example : ∃ e, Occurs (componentOf (ctx text) .component 40 items) .fragment (.element e) ∧ e.form = .component := by
  obtain ⟨e, -, h1, -, h2⟩ := occurs
  exact ⟨e, h2, capitalized (b := 67) (cs := []) (sound _) (ascii_unicode _) ascii_ok accepted h2 (by rw [h1]; exact tagS (by decide +kernel))
    (by decide) (by simp)⟩

/-- `attribute_name`, `attribute_value`, `element_directives` and `element_value` hold for its attributes. -/
example : ∃ e, Occurs (componentOf (ctx text) .component 40 items) .fragment (.element e) ∧ ∀ a, .attribute a ∈ e.attributes →
    (src text)[a.span.start]? = some 123 ∨ ∃ u, ValueAt (ctx text) (cmX (src text)) u a.span.stop a.value := by
  obtain ⟨e, h0, -, -, h2⟩ := occurs
  refine ⟨e, h2, fun a ha => ?_⟩
  by_cases hb : (src text)[a.span.start]? = some 123
  · exact .inl hb
  · refine .inr (element_value (sound _) (ascii_unicode _) ascii_ok accepted h2 ha hb ?_)
    rw [h0] at ha
    simp only [items, List.mem_cons, AttrItem.attribute.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [attributeFor, shorthandFor]

/-- The four forms of names: `C`, `A.b_1`, `a.b` are names of components, `A-b`, `a` and `a.` are not. -/
example : IsComponentName ascii [67] ∧ IsComponentName ascii [65, 46, 98, 95, 49] ∧ IsComponentName ascii [97, 46, 98] ∧
    ¬ ascii.char 45 ∧ ¬ kSvelte <+: [97] ∧ ¬ kSvelte <+: [65, 45, 98] := by
  refine ⟨.capitalized (by decide) (by simp), .capitalized (by decide) ?_, ?_, ?_, by decide, by decide⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [Props.char, ascii, isAsciiLetter]
  · exact .dotted (c := 97) (cs := []) (rest := 46 :: ([98] ++ [])) (by decide) (by simp) (by simp)
      (.cons (by simp) (by simp [Props.char, ascii, isAsciiLetter]) .nil)
  · simp [Props.char, ascii, isAsciiLetter]

/-- A component with elements of every class, whose names are in scope or not. -/
def names : String := "<C/><A.b/><a.b/><A-b></A-b><a/><p a=/>{a}</p>"

/-- The name, the form, the end and the number of attributes of each element. -/
def shapes (s : String) : Option (List (String × Bool × Bool × Nat)) :=
  (construct (ctx s) (cmX (src s))).map fun c => c.fragment.filterMap fun
    | .element e => some (e.name, e.form == .component, e.ending == .selfClosing, e.attributes.length)
    | _ => none

-- `names` is matched: `capitalized`, `dotted`, `custom_element`, `regular` and `slash_element` have an
-- element that satisfies their hypotheses
#guard shapes names == some [("C", true, true, 0), ("A.b", true, true, 0), ("a.b", true, true, 0), ("A-b", false, false, 0),
  ("a", false, true, 0), ("p", false, false, 1)]

-- attr.syntax.separator: an unquoted value goes on after the `}` of its expression chunk, so that
-- `a={a}b="1"` is not two attributes but a syntax error, and `a={a}{a}` is one attribute; `{a}b` is two
#guard shapes "<a a={a}b=\"1\"/>" == none
#guard shapes "<a a={a}{a}/>" == some [("a", false, true, 1)]
#guard shapes "<a {a}b/>" == some [("a", false, true, 2)]

/-! ## Names and directives -/

/-- `name_accepted`: the name ``a,<`{`` in front of a space. -/
example : Pkg91AnnexBLegacy01.ItemAt (ctx "a,<`{ ") (cmX (src "a,<`{ ")) 0 6 (.attribute (attributeFor (ctx "a,<`{ ") 0 5 6 .boolean)) :=
  name_accepted (sound _) (cmL _) (by decide) (name_of (by decide +kernel)) (no_dir (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `directive_accepted`: `on:a:b ` is a directive, and so is `on:`; `onx:a` is not. -/
example : (∃ j D, ItemText (ctx "on:a:b ") (cmX (src "on:a:b ")) 0 j (.directive D) ∧ D.kind = .on) ∧
    (∃ j D, ItemText (ctx "on: ") (cmX (src "on: ")) 0 j (.directive D) ∧ D.kind = .on) ∧ ¬ DirectiveAt (src "onx:a") 0 :=
  ⟨directive_accepted (sound _) (p := ([111, 110, 58], .on)) (n := 6) (w := 7) (at_row 1 rfl) (by decide +kernel) (name_of (by decide +kernel))
      (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel),
    directive_accepted (sound _) (p := ([111, 110, 58], .on)) (n := 3) (w := 4) (at_row 1 rfl) (by decide +kernel) (name_of (by decide +kernel))
      (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel), no_dir (by decide +kernel)⟩

/-- `directive_value_accepted`: `on:a = "b"c` is a directive with the value `b`, which ends at the quote, although
    a name follows. -/
example : ∃ D, ItemText (ctx "on:a = \"b\"c") (cmX (src "on:a = \"b\"c")) 0 10 (.directive D) ∧ D.kind = .on ∧
    D.value = some (.chunks .double [.text ((ctx "on:a = \"b\"c").str 8 9) ((ctx "on:a = \"b\"c").decoded true 8 9) ⟨8, 9⟩]) ∧ D.span = ⟨0, 10⟩ :=
  directive_value_accepted (sound _) (p := ([111, 110, 58], .on)) (n := 4) (w := 5) (u := 7) (at_row 1 rfl) (by decide +kernel)
    (name_of (by decide +kernel)) (runOf (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel))
    (quoted_text (q := .double) (by decide) (by decide) (by decide +kernel)
      (chars fun k h1 h2 => by
        have : k = 8 := by omega
        subst this; exact ⟨98, by decide +kernel, by decide, by decide⟩) (by decide +kernel))

-- the hypotheses of `slash_directive`, `element_directive` and `element_directive_value` hold for elements that
-- are matched: the values of the directives of `<p on:a=/>{a}</p>` and `<a on:a={a}on:b/>`
/-- The start, the end and the number of chunks of the value of each directive, and the end of its element. -/
def directives (s : String) : Option (List (Nat × Nat × Option Nat × Bool)) :=
  (construct (ctx s) (cmX (src s))).map fun c => c.fragment.flatMap fun
    | .element e => e.attributes.filterMap fun
      | .directive d => some (d.span.start, d.span.stop, d.value.map (·.chunkList.length), e.ending == .selfClosing)
      | _ => none
    | _ => []
#guard directives "<p on:a=/>{a}</p>" == some [(3, 9, some 1, false)]
#guard directives "<a on:a='{a}'on:b/>" == some [(3, 13, some 1, true), (13, 17, none, true)]
#guard directives "<a on:a={a}on:b/>" == some [(3, 15, some 2, true)]

/-- `shorthand`: `{ a }` and `a = {a}`. -/
example : ∃ A A', ItemText (ctx "{ a }") (cmX (src "{ a }")) 0 5 (.attribute A) ∧ ItemText (ctx "a = {a}") (cmX (src "a = {a}")) 0 7 (.attribute A') ∧
    A.name = (ctx "{ a }").str 2 3 ∧ meaning A = meaning A' :=
  shorthand (C := ctx "{ a }") (C' := ctx "a = {a}") (a := 2) (b := 3) (e := 4) (n := 1) (w := 2) (u := 4) (x := 5) (y := 6) (sound _) (sound _)
    (by decide +kernel) (runOf (by decide +kernel)) (ident (by decide +kernel)) (runOf (by decide +kernel)) (by decide +kernel) (by decide)
    (name_of (by decide +kernel)) (no_dir (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel))
    ⟨by decide +kernel, runOf (by decide +kernel), by decide +kernel, 6, runOf (by decide +kernel), by decide +kernel, rfl⟩ (.inl (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-! ## Values -/

/-- `unquoted_text`: `b/c}` in front of `/>`. -/
example : ValueAt (ctx "b/c}/>") (cmX (src "b/c}/>")) 0 4
    (.chunks .unquoted [.text ((ctx "b/c}/>").str 0 4) ((ctx "b/c}/>").decoded true 0 4) ⟨0, 4⟩]) := by
  have key : ∀ k < 4, ((src "b/c}/>")[k]?.any fun c => c != 123 && !inRanges c Pkg91AnnexBLegacy01.endRanges) = true ∧
      ¬ ((src "b/c}/>")[k]? = some 47 ∧ (src "b/c}/>")[k + 1]? = some 62) := by decide +kernel
  refine unquoted_text (by decide) (fun k _ h2 => ?_) (.inr (.inl ⟨by decide +kernel, by decide +kernel⟩))
  obtain ⟨h3, h4⟩ := key k h2
  obtain ⟨c, hc⟩ : ∃ c, (src "b/c}/>")[k]? = some c := by
    cases hs : (src "b/c}/>")[k]? with
    | none => rw [hs] at h3; cases h3
    | some c => exact ⟨c, rfl⟩
  have h5 : (c != 123 && !inRanges c Pkg91AnnexBLegacy01.endRanges) = true := by rw [hc] at h3; exact h3
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h5
  refine ⟨c, hc, h5.1, ?_⟩
  rintro (h | h | ⟨d, hd, h⟩)
  · rw [show (ctx "b/c}/>").S[k]? = some c from hc] at h; cases h
  · exact h4 h
  · rw [show (ctx "b/c}/>").S[k]? = some c from hc] at hd; cases hd
    rw [(Pkg91AnnexBLegacy01.endRanges_iff c).mpr h] at h5; cases h5.2

/-- `brace_value`, `quoted_value`: `"{a}"`; the `{` begins an expression chunk. -/
example : ∃ v, ValueAt (ctx "\"{a}\"") (cmX (src "\"{a}\"")) 0 5 v ∧ ∃ s x y p, .expression (exprOf (ctx "\"{a}\"") x y) ⟨s, p⟩ ∈ v.chunkList := by
  have h : ValueAt (ctx "\"{a}\"") (cmX (src "\"{a}\"")) 0 5 _ :=
    .quoted (q := .double) (t := 4) (cs := [_]) (by decide) (by decide +kernel)
      (.expression (x := 2) (y := 3) ⟨by decide +kernel, runOf (by decide +kernel), by decide +kernel, 3, runOf (by decide +kernel), by decide +kernel, rfl⟩ .nil)
      (by decide +kernel) rfl
  obtain ⟨s, x, y, p, h1, -⟩ := brace_value (k := 1) h (by decide) (by decide) (by decide +kernel)
  exact ⟨_, h, s, x, y, p, h1⟩

/-- attr.value.slash: `slash_accepted` holds for `<p a=/>a</p>`: the start tag ends at the `>`. -/
example : Opens (src "<p a=/>a</p>") (cmX (src "<p a=/>a</p>")) 0 [112] 6 :=
  slash_accepted (C := ctx "<p a=/>a</p>") (p := 2) (k := 3) (n := 4) (w := 4) (u := 5) (sound _) (cmL _) (tagS (by decide +kernel))
    ⟨by decide +kernel, by decide +kernel, nowhere (by decide) (by decide +kernel)⟩ rfl (runOf (by decide +kernel)) (by decide) (name_of (by decide +kernel))
    (no_dir (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

end SvelteSyntax.Pkg02Markup04.Examples
