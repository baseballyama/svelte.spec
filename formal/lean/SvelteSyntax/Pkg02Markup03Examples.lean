/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the hypotheses of the theorems of
  `Pkg02Markup03*.lean` hold for concrete source texts (sec-elements-syntax, sec-void-elements,
  sec-raw-text-elements, sec-implicitly-closed-elements).

  The external nonterminals are those of the small language of `Pkg09ControlFlow01Examples`, in which
  `a` is the only expression, with the uppercase ASCII letters.
-/
import SvelteSyntax.Pkg02Markup03Accept
import SvelteSyntax.Pkg02Markup03Compose
import SvelteSyntax.Pkg02Markup02Examples
import SvelteSyntax.Pkg15Components01Examples

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg09ControlFlow01.Examples (src runOf)
open SvelteSyntax.Pkg15Components01 (EndTagAt)
open SvelteSyntax.Pkg15Components01.Examples (cmX cmA cmMatch endS)

/-! ## `element_accepted` -/

instance (w : List Nat) : Decidable (Normal w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))


/-- A match of a nonterminal, computed, in every context. -/
theorem everywhere {S : Array Nat} {n i j : Nat} (hn : n ≠ NT.EndTag ∧ n ≠ NT.RegularElementMismatchedEnd)
    (h : ((interp grammar S (cmX S) 60 (.ref n) i []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (j, []))) :
    ∃ ts, ∀ Δ, MatchT grammar S (cmX S) (.ref n) i Δ (some (j, Δ, ts)) := by
  obtain ⟨r, h1, h2⟩ := (cmMatch h).toMatchT
  cases r with
  | none => cases h2
  | some p => obtain ⟨p1, p2, p3⟩ := p; cases h2; exact ⟨p3, fun Δ => ref_env hn h1 Δ⟩

theorem nowhere {S : Array Nat} {n i : Nat} (hn : n ≠ NT.EndTag ∧ n ≠ NT.RegularElementMismatchedEnd)
    (h : ((interp grammar S (cmX S) 60 (.ref n) i []).map fun r => r.map fun p => (p.1, p.2.1)) = some none) (Δ : Env) :
    MatchT grammar S (cmX S) (.ref n) i Δ none := by
  obtain ⟨r, h1, h2⟩ := (cmMatch h).toMatchT
  cases r with
  | none => exact ref_env hn h1 Δ
  | some p => cases h2

/-- A start tag, computed. -/
theorem tagS {S : Array Nat} {i : Nat} {w : List Nat} (h : S[i]? = some 60 ∧ w ≠ [] ∧ litAt S false w (i + 1) = true ∧
    w.all (fun c => !Pkg15Components01.isNameEnd c) = true ∧ (S[i + 1 + w.length]?.all Pkg15Components01.isNameEnd) = true) : TagAt S i w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, by simpa using h4, fun d hd => by rw [hd] at h5; exact h5⟩

/-- `element_accepted` for a source text whose element begins at 0. -/
theorem accepted {s : String} {w : List Nat} {m j : Nat} (h : (src s)[0]? = some 60 ∧ w ≠ [] ∧ litAt (src s) false w 1 = true ∧
      w.all (fun c => !Pkg15Components01.isNameEnd c) = true ∧ ((src s)[0 + 1 + w.length]?.all Pkg15Components01.isNameEnd) = true)
    (h1 : litAt (src s) false [33, 45, 45] 1 = false ∧ litAt (src s) false [115, 118, 101, 108, 116, 101, 58] 1 = false)
    (h2 : ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.RegularElementComponentName) 1 []).map fun r => r.map fun p => (p.1, p.2.1)) = some none)
    (h3 : ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.StartTag) (0 + 1 + w.length) []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (m, [])))
    (h4 : Reads (src s) (cmX (src s)) w m j) :
    ∃ us, MatchT grammar (src s) (cmX (src s)) (.ref NT.Node) 0 [] (some (j, [], us)) := by
  obtain ⟨ts, hs⟩ := everywhere (by decide) h3
  exact element_accepted (cmA _).sound (tagS h) hs h4 ⟨h1.1, h1.2, nowhere (by decide) h2⟩ []

/-- `Reads.content`, computed. -/
theorem contentS {S : Array Nat} {w : List Nat} {m k t j en} (h : Normal w) (h1 : S[m]? = some 62) (h2 : ContentOf w k)
    (h3 : ((interp grammar S (cmX S) 60 (.ref k) (m + 1) []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (t, [])))
    (h4 : EndAt S w t j en) : Reads S (cmX S) w m j := by
  obtain ⟨r, h5, h6⟩ := (cmMatch h3).toMatchT
  cases r with
  | none => cases h6
  | some p => obtain ⟨p1, p2, p3⟩ := p; cases h6; exact .content h h1 h2 h5 h4

/-- markup.element.end-tag-whitespace: an end tag with white space, `<p>x</p\n >` -/
example : ∃ us, MatchT grammar (src "<p>x</p\n >") (cmX (src "<p>x</p\n >")) (.ref NT.Node) 0 [] (some (10, [], us)) :=
  accepted (w := [112]) (m := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (contentS (k := 47) (t := 4) (by decide +kernel) (by decide +kernel) (.inl ⟨(.lit [112] false, 47, 36), by simp [fams], by decide +kernel, rfl⟩)
      (by decide +kernel) (.endTag (g := 9) (endS (by decide +kernel))))

/-- html.autoclose.start-tag: the first element of `<li>x<li>` ends in front of the second start tag. -/
example : ∃ us, MatchT grammar (src "<li>x<li>") (cmX (src "<li>x<li>")) (.ref NT.Node) 0 [] (some (5, [], us)) :=
  accepted (w := [108, 105]) (m := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (contentS (k := 45) (t := 5) (by decide +kernel) (by decide +kernel) (.inl ⟨(.lit [108, 105] false, 45, 34), by simp [fams], by decide +kernel, rfl⟩)
      (by decide +kernel) (.startTag (c := [108, 105]) (tagS (by decide +kernel)) (by decide +kernel)))

/-- html.autoclose.end-tag: `<b>x</i>` ends in front of the end tag of another element. -/
example : ∃ us, MatchT grammar (src "<b>x</i>") (cmX (src "<b>x</i>")) (.ref NT.Node) 0 [] (some (4, [], us)) :=
  accepted (w := [98]) (m := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (contentS (k := NT.Fragment) (t := 4) (by decide +kernel) (by decide +kernel) (.inr ⟨by decide +kernel, rfl⟩)
      (by decide +kernel) (.otherEndTag (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- markup.void.case-sensitive: `<bR>x</bR>` has content and an end tag. -/
example : ∃ us, MatchT grammar (src "<bR>x</bR>") (cmX (src "<bR>x</bR>")) (.ref NT.Node) 0 [] (some (10, [], us)) :=
  accepted (w := [98, 82]) (m := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (contentS (k := NT.Fragment) (t := 5) (by decide +kernel) (by decide +kernel) (.inr ⟨by decide +kernel, rfl⟩)
      (by decide +kernel) (.endTag (g := 9) (endS (by decide +kernel))))

/-- markup.void.no-content: `<br>` and `<br />`; markup.self-closing.empty: `<b/>` -/
example : (∃ us, MatchT grammar (src "<br>x") (cmX (src "<br>x")) (.ref NT.Node) 0 [] (some (4, [], us))) ∧
    (∃ us, MatchT grammar (src "<br />x") (cmX (src "<br />x")) (.ref NT.Node) 0 [] (some (6, [], us))) ∧
    ∃ us, MatchT grammar (src "<b/>x") (cmX (src "<b/>x")) (.ref NT.Node) 0 [] (some (4, [], us)) :=
  ⟨accepted (w := [98, 114]) (m := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.void (by decide +kernel) (by decide +kernel)),
    accepted (w := [98, 114]) (m := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.self (by decide +kernel) (by decide +kernel)),
    accepted (w := [98]) (m := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.self (by decide +kernel) (by decide +kernel))⟩

/-- markup.raw-text.content: in `<style>{</style >&</style>` the first end tag with white space is text. -/
example : ∃ us, MatchT grammar (src "<style>{</style >&</style>") (cmX (src "<style>{</style >&</style>")) (.ref NT.Node) 0 [] (some (26, [], us)) :=
  accepted (w := stringToCps "style") (m := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.raw (t := 18) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by
      have : ∀ x < 18, 6 + 1 ≤ x → litAt (src "<style>{</style >&</style>") false (rawClose (stringToCps "style")) x = false := by decide +kernel
      exact fun x h1 h2 => this x h2 h1))

/-- markup.textarea.content: `<textarea><b>{a}</TEXTAREA x>` -/
example : ∃ us, MatchT grammar (src "<textarea><b>{a}</TEXTAREA x>") (cmX (src "<textarea><b>{a}</TEXTAREA x>")) (.ref NT.Node) 0 [] (some (29, [], us)) := by
  refine accepted (w := Pkg02Markup02.textarea) (m := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  obtain ⟨ts, h⟩ := everywhere (S := src "<textarea><b>{a}</TEXTAREA x>") (n := NT.RegularElementTextareaContent) (i := 10) (j := 16) (by decide) (by decide +kernel)
  refine .area rfl (by decide +kernel) (h []) ⟨by decide +kernel, by decide +kernel, .inr ⟨⟨32, by decide +kernel, SvelteSyntax.Pkg00Front01.WhiteSpace.space⟩, 28, by decide, ?_, by decide +kernel, rfl⟩⟩
  have : ∀ m < 28, 16 + 10 < m → (src "<textarea><b>{a}</TEXTAREA x>")[m]? ≠ some 62 := by decide +kernel
  exact fun m h1 h2 => this m h2 h1

/-! ## Texts, comments and expression tags -/

/-- markup.comment.syntax: `<!---->` and `<!-- -- > -->` -/
example : Match grammar (src "<!---->") (cmX (src "<!---->")) (.ref NT.Node) 0 [] (some (7, [])) :=
  comment_accepted (k := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun m h1 h2 => by omega) []
example : Match grammar (src "<!-- -- > -->") (cmX (src "<!-- -- > -->")) (.ref NT.Node) 0 [] (some (13, [])) :=
  comment_accepted (k := 10) (by decide +kernel) (by decide) (by decide +kernel) (by
    have : ∀ m < 10, 0 + 4 ≤ m → SvelteSyntax.Errors.hasAt (src "<!-- -- > -->") m "-->" = false := by decide +kernel
    exact fun m h1 h2 => this m h2 h1) []

/-- text.syntax.delimiters: `a>}` in front of `<` -/
example : Match grammar (src "a>}<b>") (cmX (src "a>}<b>")) (.ref NT.Node) 0 [] (some (3, [])) := by
  refine text_accepted ⟨by decide, ?_, fun c h => ?_⟩ []
  · intro m _ hm
    have : ∀ m < 3, (src "a>}<b>")[m]?.isSome = true ∧ (src "a>}<b>")[m]? ≠ some 60 ∧ (src "a>}<b>")[m]? ≠ some 123 := by decide +kernel
    obtain ⟨h1, h2, h3⟩ := this m hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨c, hc, fun h => h2 (h ▸ hc), fun h => h3 (h ▸ hc)⟩
  · have : (src "a>}<b>")[3]? = some 60 := by decide +kernel
    rw [this] at h; cases h; exact .inl rfl

/-- markup.expression-tag.syntax: `{ a\n}` -/
example : MatchT grammar (src "{ a\n}") (cmX (src "{ a\n}")) (.ref NT.Node) 0 []
    (some (5, [], [.node NT.Node 0 5 [.node NT.ExpressionTag 0 5 [.ext .expression 2 3]]])) :=
  expressionTag_accepted (cmA _).sound (a := 2) (b := 3) (z := 4) (by decide +kernel) (runOf (by decide +kernel)) (by unfold Pkg02Markup01.ReservedStart; decide +kernel)
    (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (fun b' z' h => by cases h) []

/-- `delimiter_named`: `lt;` is a name that is not a legacy name of a table that satisfies `tableOk`. -/
example : Pkg02Markup02.tableOk [(stringToCps "lt;", [60])] = true ∧ ¬ Pkg02Markup02.Legacy (stringToCps "lt;") := by decide +kernel

/-! ## `component_accepted` -/

/-- `Opens`, computed. -/
theorem opensS {S : Array Nat} {i m : Nat} {w : List Nat} (h : S[i]? = some 60 ∧ w ≠ [] ∧ litAt S false w (i + 1) = true ∧
      w.all (fun c => !Pkg15Components01.isNameEnd c) = true ∧ (S[i + 1 + w.length]?.all Pkg15Components01.isNameEnd) = true)
    (h1 : litAt S false [33, 45, 45] (i + 1) = false ∧ litAt S false [115, 118, 101, 108, 116, 101, 58] (i + 1) = false)
    (h2 : ((interp grammar S (cmX S) 60 (.ref NT.RegularElementComponentName) (i + 1) []).map fun r => r.map fun p => (p.1, p.2.1)) = some none)
    (h3 : ((interp grammar S (cmX S) 60 (.ref NT.StartTag) (i + 1 + w.length) []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (m, []))) :
    Opens S (cmX S) i w m :=
  ⟨tagS h, ⟨h1.1, h1.2, nowhere (by decide) h2⟩, everywhere (by decide) h3⟩

/-- `TextPlace`, computed. -/
theorem textS {S : Array Nat} {i j : Nat} (h : i < j ∧ (∀ m < j, i ≤ m → S[m]?.isSome = true ∧ S[m]? ≠ some 60 ∧ S[m]? ≠ some 123) ∧
    (S[j]? = none ∨ S[j]? = some 60 ∨ S[j]? = some 123)) : Pkg02Markup02.TextPlace S i j := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun m h4 h5 => ?_, fun c hc => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := h2 m h5 h4
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp g1
    exact ⟨c, hc, fun h => g2 (h ▸ hc), fun h => g3 (h ▸ hc)⟩
  · rcases h3 with h | h | h <;> rw [h] at hc <;> cases hc <;> simp

/-- No start tag begins at a text. -/
theorem no_tagS {S : Array Nat} {i : Nat} (h : S[i]? ≠ some 60) {v : List Nat} : ¬ TagAt S i v := fun x => h x.lt

/-- Every start tag at a place has the name that is there. -/
theorem onlyS {S : Array Nat} {i : Nat} {w : List Nat} (x : TagAt S i w) {P : List Nat → Prop} (h : P w) : ∀ v, TagAt S i v → P v :=
  fun _ y => x.unique y ▸ h

def list : String := "<ul><li>a<li>b</ul >"

/-- html.autoclose.start-tag, html.autoclose.end-tag, markup.element.end-tag-whitespace: the hypotheses of
    `component_accepted` hold for `<ul><li>a<li>b</ul >`: the first `li` ends in front of the second start
    tag, and the second in front of the end tag of the `ul`. -/
example (C : Ctx) (hC : C.S = src list) : ∃ c, construct C (cmX (src list)) = some c := by
  have ul : Opens (src list) (cmX (src list)) 0 [117, 108] 3 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have li1 : Opens (src list) (cmX (src list)) 4 [108, 105] 7 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have li2 : Opens (src list) (cmX (src list)) 9 [108, 105] 12 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t1 : NodesAt (src list) (cmX (src list)) [108, 105] false 8 9 :=
    .node (fun _ _ x => absurd x (no_tagS (by decide +kernel))) (whole_text (textS (by decide +kernel)))
      (fun _ x => absurd x (no_tagS (by decide +kernel))) .done
  have t2 : NodesAt (src list) (cmX (src list)) [108, 105] false 13 14 :=
    .node (fun _ _ x => absurd x (no_tagS (by decide +kernel))) (whole_text (textS (by decide +kernel)))
      (fun _ x => absurd x (no_tagS (by decide +kernel))) .done
  have e1 : ElementAt (src list) (cmX (src list)) 4 9 true :=
    .closed li1 (by decide +kernel) (by decide +kernel) t1 li2.tag (by decide +kernel)
  have e2 : ElementAt (src list) (cmX (src list)) 9 14 false :=
    .other li2 (by decide +kernel) (by decide +kernel) t2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : ElementAt (src list) (cmX (src list)) 0 20 false :=
    .ended (g := 19) ul (by decide +kernel) (by decide +kernel)
      (.element (fun _ => onlyS li1.tag (by decide +kernel)) e1 (.element (fun h => by cases h) e2 .done)) (endS (by decide +kernel))
  have hs : (src list).size = 20 := by decide +kernel
  have top : TopAt (src list) (cmX (src list)) 0 := .element (onlyS ul.tag (by decide +kernel)) e (hs ▸ .done)
  rw [← hC] at top ⊢
  exact component_accepted (by rw [hC]; exact (cmA _).sound) top

def area : String := "<textarea><b>{a}</b></TEXTAREA x>"

/-- markup.textarea.content: element syntax and an expression tag in a `textarea` -/
example : Whole (src area) (cmX (src area)) 0 33 := by
  have h : Opens (src area) (cmX (src area)) 0 Pkg02Markup02.textarea 9 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have txt : ∀ m, (src area)[m]?.isSome = true ∧ (src area)[m]? ≠ some 123 ∧
      (litAt (src area) false [60, 47] m = false ∨ litAt (src area) true Pkg02Markup02.textarea (m + 2) = false) →
      AreaText (src area) m := by
    rintro m ⟨h1, h2, h3⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h1
    refine ⟨⟨c, hc, fun h => h2 (h ▸ hc)⟩, fun j hj => ?_⟩
    rcases h3 with h3 | h3
    · rw [hj.1] at h3; cases h3
    · rw [hj.2.1] at h3; cases h3
  have tag : ExprAt (src area) (cmX (src area)) 13 16 :=
    ⟨14, 15, 15, by decide +kernel, runOf (by decide +kernel), by decide +kernel, runOf (by decide +kernel), by decide +kernel, rfl⟩
  refine elementAt_accepted (cmA _).sound (.area (t := 20) h (by decide +kernel) ?_ ⟨by decide +kernel, by decide +kernel,
    .inr ⟨⟨32, by decide +kernel, SvelteSyntax.Pkg00Front01.WhiteSpace.space⟩, 32, by decide, ?_, by decide +kernel, rfl⟩⟩)
  · exact .text (txt _ (by decide +kernel)) (.text (txt _ (by decide +kernel)) (.text (txt _ (by decide +kernel))
      (.tag tag (.text (txt _ (by decide +kernel)) (.text (txt _ (by decide +kernel)) (.text (txt _ (by decide +kernel))
        (.text (txt _ (by decide +kernel)) .done)))))))
  · have : ∀ m < 32, 20 + 10 < m → (src area)[m]? ≠ some 62 := by decide +kernel
    exact fun m h1 h2 => this m h2 h1

/-! ## A component -/

/-- A component with every kind of regular element (sec-elements-syntax) and every way in which one is
    closed (sec-implicitly-closed-elements). -/
def sample : String :=
  "<ul id=\"u\"><li>&#60;<li>2<b/></ul ><div><p>q<i>r</div><br><hr /><bR>a</bR><i><style>{a}</style></i><textarea>&#38;{a}</textarea><p><b><p></b></p><!--c-->}"

def sampleCtx : Ctx := { S := src sample, ts := false, refs := [(stringToCps "lt;", [60])], topLevel := fun _ => [] }

/-- The nodes of `sample`, with the names, the ends and the contents of its elements. -/
def shape : Nat → Node → String
  | 0, _ => ""
  | n + 1, .element e =>
    let en := match e.ending with | .endTag => "e" | .implicit => "i" | .void => "v" | .selfClosing => "s"
    e.name ++ ":" ++ en ++ "[" ++ String.join (e.children.map (shape n)) ++ "]"
  | _, .text t => "'" ++ t.data ++ "'"
  | _, .comment c => "#" ++ c.data
  | _, .expressionTag t => "{" ++ t.expr.text ++ "}"
  | _, _ => "?"

-- `sample` is matched (the hypothesis of the theorems about components). Its elements satisfy the
-- hypotheses of `regular_element`, `void_element`, `self_closing_element`, `raw_text_element`,
-- `textarea_element`, `end_tag`, `end_tag_names`, `implicit_end`, `closed_by_start_tag`,
-- `no_closing_child` (the `p` in the `b`), `nested_whole` and `closed_by_end_tag`; its texts, comment
-- and expression tag, those of `delimiters`, `delimiter_reference`, `comment_node` and
-- `expressionTag_node`
#guard ((construct sampleCtx (cmX (src sample))).map fun c => c.fragment.map (shape 5)) ==
  some ["ul:e[li:i['<']li:i['2'b:s[]]]", "div:e[p:i['q'i:i['r']]]", "br:v[]", "hr:s[]", "bR:e['a']", "i:e[style:e['{a}']]",
    "textarea:e['&'{a}]", "p:e[b:e[p:i[]]]", "#c", "'}'"]

/-- The next sibling of an element that a start tag closes, in the table of sec-closed-by-start-tag. -/
example : closesByStartTag (stringToCps "li") (stringToCps "li") = true ∧ closesByStartTag (stringToCps "p") (stringToCps "div") = true ∧
    closesByStartTag (stringToCps "p") (stringToCps "b") = false ∧ closesByStartTag (stringToCps "div") (stringToCps "p") = false := by
  decide +kernel

end SvelteSyntax.Pkg02Markup03
