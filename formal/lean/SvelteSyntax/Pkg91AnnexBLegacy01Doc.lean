/-
  Annex D.4 (SvelteSyntax), work package 91-annex-b-legacy-01: whole source texts with an `on:` or
  `let:` directive.

  `dir_component` proves that the construction of the abstract syntax succeeds on `<tag D />` for
  each kind of element that legacy.on.syntax and legacy.let.early.placement list, for every
  directive `D` that is an item of the start tag, and gives the component whose only node is that
  element with that directive (notation.grammar.whole-input).
  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg91AnnexBLegacy01

namespace SvelteSyntax.Pkg91AnnexBLegacy01

open SvelteSyntax SvelteCore Generated Build Pkg00Front01

/-! ## The source text `<tag ... />` -/

/-- The tags of the theorem: `input` (a regular element, void), `C` (a component) and the special
    elements that legacy.on.syntax and legacy.let.early.placement list. -/
inductive Tag where
  | input
  | component
  | window
  | document
  | body
  | element
  | svelteComponent
  | self
  | fragment
deriving DecidableEq

/-- The tag name. -/
def Tag.name : Tag → String
  | .input => "input"
  | .component => "C"
  | .window => "svelte:window"
  | .document => "svelte:document"
  | .body => "svelte:body"
  | .element => "svelte:element"
  | .svelteComponent => "svelte:component"
  | .self => "svelte:self"
  | .fragment => "svelte:fragment"

/-- The code points of the tag name. -/
def Tag.cps : Tag → List Nat
  | .input => [105, 110, 112, 117, 116]
  | .component => [67]
  | .window => [115, 118, 101, 108, 116, 101, 58, 119, 105, 110, 100, 111, 119]
  | .document => [115, 118, 101, 108, 116, 101, 58, 100, 111, 99, 117, 109, 101, 110, 116]
  | .body => [115, 118, 101, 108, 116, 101, 58, 98, 111, 100, 121]
  | .element => [115, 118, 101, 108, 116, 101, 58, 101, 108, 101, 109, 101, 110, 116]
  | .svelteComponent => [115, 118, 101, 108, 116, 101, 58, 99, 111, 109, 112, 111, 110, 101, 110, 116]
  | .self => [115, 118, 101, 108, 116, 101, 58, 115, 101, 108, 102]
  | .fragment => [115, 118, 101, 108, 116, 101, 58, 102, 114, 97, 103, 109, 101, 110, 116]

/-- The first code point of the directive. -/
def Dir.first : Dir → Nat
  | .on => 111
  | .let_ => 108

/-- The start of the source text: `<`, the tag name, a space, and the first letter of `on:` or
    `let:`. -/
def Tag.start (t : Tag) (D : Dir) : List Nat := 60 :: t.cps ++ [32, D.first]

/-- What is known of the start of the source text. For `<input ` and `<C ` the answers of the
    Unicode external nonterminals on the letters of the name and on the space after it are known. -/
def Tag.known (t : Tag) (D : Dir) : Known where
  cps := t.start D
  ends := false
  ext := match t with
    | .input => fun x o => if o = 1 ∧ x = .unicodeUppercaseLetter then some none
        else if o = 1 ∧ x = .unicodeIDStart then some (some 2)
        else if x = .unicodeIDContinue then
          (if 2 ≤ o ∧ o < 6 then some (some (o + 1)) else if o = 6 then some none else none) else none
    | .component => fun x o => if o = 1 ∧ x = .unicodeUppercaseLetter then some (some 2)
        else if o = 2 ∧ x = .unicodeIDContinue then some none else none
    | _ => fun _ _ => none

/-- The end of the source text: `/>`. -/
def tail : Known where
  cps := [47, 62]
  ends := true
  ext := fun _ _ => none

/-- The position of the directive in the source text. -/
def Tag.item (t : Tag) : Nat := t.cps.length + 2

/-- The position of the end of the tag name. -/
def Tag.nameEnd (t : Tag) : Nat := t.cps.length + 1

/-- The form of the element (sec-elements-syntax, sec-special-elements-syntax-grammar). -/
def Tag.form : Tag → ElementForm
  | .input => .regular
  | .component => .component
  | .window => .special .window
  | .document => .special .document
  | .body => .special .body
  | .element => .special .element
  | .svelteComponent => .special .component
  | .self => .special .self
  | .fragment => .special .fragment

/-- The nonterminal of a special element (sec-special-elements-syntax-grammar). -/
def Tag.special? : Tag → Option Nat
  | .input | .component => none
  | .window => some NT.SvelteWindow
  | .document => some NT.SvelteDocument
  | .body => some NT.SvelteBody
  | .element => some NT.SvelteElement
  | .svelteComponent => some NT.SvelteComponent
  | .self => some NT.SvelteSelf
  | .fragment => some NT.SvelteFragment

/-- The fuel for the known part. -/
def F : Nat := 60

section
variable {D : Dir} {S : Array Nat} {X : Ext}

/-- The start tag of the element: white space, the item, white space (sec-attributes-syntax). -/
theorem mt_startTag {p i j e : Nat} {Γ : Env} {it : PNode} (hp : WsRun S p i)
    (hi : MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [it]))) (hw : WsRun S j e)
    (ht : Agrees tail S X e) :
    MatchT grammar S X (.ref NT.StartTag) p Γ (some (e, Γ, [.node NT.StartTag p e [it]])) := by
  have h0 : MatchT grammar S X (.ref NT.StartTagItem) e Γ none :=
    fails (o := 0) (n := F) ht (by decide +kernel) Γ
  have := mt_ref (n := NT.StartTag) (b := rule55) (by decide +kernel) (by decide +kernel)
    (.seqOk (.starStep (.seqOk (mt_ws Γ hp) hi) (.starDone (.seqOk (mt_ws Γ hw) h0))) (mt_ws Γ hw))
  simpa using this

/-- The node of the element. -/
def elementNode (t : Tag) (e : Nat) (ncs : Forest) (it : PNode) : PNode :=
  let cs := [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e [it]]
  match t.special? with
  | some k => .node NT.SpecialElement 0 (e + 2) [.node k 0 (e + 2) [.node NT.SpecialElementTag 0 (e + 2) cs]]
  | none => .node (if t = .input then NT.RegularElement else NT.ComponentElement) 0 (e + 2) cs

theorem ws_start (t : Tag) (hs : Agrees (t.known D) S X 0) : WsRun S t.nameEnd t.item := by
  have hc : S[t.nameEnd]? = some 32 := by
    have := hs.cps t.nameEnd (some 32) (by cases t <;> cases D <;> decide)
    simpa using this
  have hb : S[t.item]? = some D.first := by
    have := hs.cps t.item (some D.first) (by cases t <;> cases D <;> decide)
    simpa using this
  have he : t.item = t.nameEnd + 1 := rfl
  refine ⟨by omega, fun k h1 h2 => ?_, ?_⟩
  · obtain rfl : k = t.nameEnd := by omega
    exact ⟨32, hc, .space⟩
  · rintro ⟨c, h1, h2⟩
    rw [hb] at h1
    cases h1
    exact absurd ((inRanges_iff _).mpr h2) (by cases D <;> decide)

theorem and_known {K : Known} {b : Nat} (hag : Agrees K S X b) {e : Expr} {Γ : Env}
    (h : known grammar K F (.and e) 0 = some (some 0)) :
    MatchT grammar S X (.and e) b Γ (some (b, Γ, [])) := by
  obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hag F (.and e) 0 (some 0) h Γ
  generalize hq : Expr.and e = q at hv
  cases hv with
  | @and _ _ _ r h => cases hq; cases r with
    | none => cases hve
    | some p => exact .and h
  | _ => cases hq

/-- The element `<tag ... />` (sec-elements-syntax, sec-special-elements-syntax-grammar). -/
theorem mt_element (t : Tag) {j e : Nat} {Γ : Env} {it : PNode} (hs : Agrees (t.known D) S X 0)
    (hi : ∀ Γ, MatchT grammar S X (.ref NT.StartTagItem) t.item Γ (some (j, Γ, [it])))
    (hw : WsRun S j e) (ht : Agrees tail S X e) :
    ∃ ncs, MatchT grammar S X (.ref NT.Element) 0 Γ
      (some (e + 2, Γ, [.node NT.Element 0 (e + 2) [elementNode t e ncs it]])) := by
  have h14 : MatchT grammar S X (.ref 14) 0 Γ none :=
    fails (o := 0) (n := F) hs (by cases t <;> cases D <;> decide +kernel) Γ
  have hlt : ∀ Γ, MatchT grammar S X (.lit [60] false) 0 Γ (some (1, Γ, [])) := fun Γ =>
    mt_lit_some Γ (litAt_one.mpr (by simpa using hs.cps 0 (some 60) (by cases t <;> cases D <;> decide)))
  have h47 : S[e]? = some 47 := by simpa using ht.cps 0 (some 47) (by decide)
  have h62 : S[e + 1]? = some 62 := ht.cps 1 (some 62) (by decide)
  obtain ⟨ncs, hn⟩ := matches_ref (o := 1) (o' := t.nameEnd) (n := F) (k := NT.ElementName) hs
    (by cases t <;> cases D <;> decide +kernel) (by decide +kernel) Γ
  simp only [Nat.zero_add] at hn
  have hst := fun Γ => mt_startTag (ws_start t hs) (hi Γ) hw ht
  have hcap := MatchT.capture (x := 0) hn
  have hgt : litAt S false [47, 62] e = true := by simp [litAt, h47, h62]
  have h126 := mt_ref (n := NT.SpecialElementTag) (b := rule126) (by decide +kernel) (by decide +kernel)
    (.seqOk (hlt Γ) (.seqOk hcap (.seqOk (hst _) (.choiceOk (mt_lit_some _ hgt)))))
  have h118 : t.special? = none → MatchT grammar S X (.ref 118) 0 Γ none := fun h =>
    fails (o := 0) (n := F) hs (by cases t <;> first | (cases h; done) | (cases D <;> decide +kernel)) Γ
  have f : ∀ k, known grammar (t.known D) F (.ref k) 0 = some none →
      MatchT grammar S X (.ref k) 0 Γ none := fun k h => fails (o := 0) (n := F) hs h Γ
  have fin : ∀ {k cs}, MatchT grammar S X (.ref 118) 0 Γ
      (some (e + 2, Γ, [.node NT.SpecialElement 0 (e + 2) [.node k 0 (e + 2) cs]])) →
      MatchT grammar S X (.ref NT.Element) 0 Γ (some (e + 2, Γ, [.node NT.Element 0 (e + 2)
        [.node NT.SpecialElement 0 (e + 2) [.node k 0 (e + 2) cs]]])) := fun h =>
    mt_ref (n := NT.Element) (b := rule21) (by decide +kernel) (by decide +kernel)
      (.choiceNext h14 (.choiceOk h))
  refine ⟨ncs, ?_⟩
  cases t with
  | input =>
    have h117 : MatchT grammar S X (.ref 117) 0 Γ none := f 117 (by cases D <;> decide +kernel)
    have hv' : MatchT grammar S X (.and (.seq (.lit [60] false) (.ref 26))) 0 Γ (some (0, Γ, [])) :=
      and_known hs (by cases D <;> decide +kernel)
    have hgt : ∀ Γ, MatchT grammar S X (.seq (.opt (.lit [47] false)) (.lit [62] false)) e Γ
        (some (e + 2, Γ, [])) := fun Γ => by
      simpa using MatchT.seqOk (.optOk (mt_lit_some (X := X) Γ (litAt_one.mpr h47)))
        (mt_lit_some Γ (litAt_one.mpr h62))
    have h25 := mt_ref (n := 25) (b := rule25) (by decide +kernel) (by decide +kernel)
      (.choiceOk (.seqOk hv' (.seqOk (hlt Γ) (.seqOk hcap (.seqOk (hst _) (hgt _))))))
    have := mt_ref (n := NT.Element) (b := rule21) (by decide +kernel) (by decide +kernel)
      (.choiceNext h14 (.choiceNext (h118 rfl) (.choiceNext h117 h25)))
    simpa [elementNode, Tag.special?] using this
  | component =>
    obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hs F (.and (.ref 29)) 1 (some 1)
      (by cases D <;> decide +kernel) Γ
    have hv' : MatchT grammar S X (.and (.ref 29)) 1 Γ (some (1, Γ, [])) := by
      generalize hq : Expr.and (.ref 29) = q at hv
      cases hv with
      | @and _ _ _ r h => cases hq; cases r with
        | none => cases hve
        | some p => exact .and h
      | _ => cases hq
    have h117 := mt_ref (n := 117) (b := rule117) (by decide +kernel) (by decide +kernel)
      (.seqOk (hlt Γ) (.seqOk hv' (.seqOk hcap (.seqOk (hst _) (.choiceOk (mt_lit_some _ hgt))))))
    have := mt_ref (n := NT.Element) (b := rule21) (by decide +kernel) (by decide +kernel)
      (.choiceNext h14 (.choiceNext (h118 rfl) (.choiceOk h117)))
    simpa [elementNode, Tag.special?] using this
  | window =>
    have hk := mt_ref (n := 120) (b := rule120) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceOk hk)))
    simpa [elementNode, Tag.special?] using this
  | document =>
    have hk := mt_ref (n := 121) (b := rule121) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceNext (f 120 (by cases D <;> decide +kernel))
        (.choiceOk hk))))
    simpa [elementNode, Tag.special?] using this
  | body =>
    have hk := mt_ref (n := 122) (b := rule122) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceNext (f 120 (by cases D <;> decide +kernel))
        (.choiceNext (f 121 (by cases D <;> decide +kernel))
        (.choiceOk hk)))))
    simpa [elementNode, Tag.special?] using this
  | element =>
    have hk := mt_ref (n := 123) (b := rule123) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceNext (f 120 (by cases D <;> decide +kernel))
        (.choiceNext (f 121 (by cases D <;> decide +kernel))
        (.choiceNext (f 122 (by cases D <;> decide +kernel))
        (.choiceOk hk))))))
    simpa [elementNode, Tag.special?] using this
  | svelteComponent =>
    have hk := mt_ref (n := 127) (b := rule127) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceNext (f 120 (by cases D <;> decide +kernel))
        (.choiceNext (f 121 (by cases D <;> decide +kernel))
        (.choiceNext (f 122 (by cases D <;> decide +kernel))
        (.choiceNext (f 123 (by cases D <;> decide +kernel))
        (.choiceNext (f 124 (by cases D <;> decide +kernel))
        (.choiceOk hk))))))))
    simpa [elementNode, Tag.special?] using this
  | self =>
    have hk := mt_ref (n := 128) (b := rule128) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceNext (f 120 (by cases D <;> decide +kernel))
        (.choiceNext (f 121 (by cases D <;> decide +kernel))
        (.choiceNext (f 122 (by cases D <;> decide +kernel))
        (.choiceNext (f 123 (by cases D <;> decide +kernel))
        (.choiceNext (f 124 (by cases D <;> decide +kernel))
        (.choiceNext (f 127 (by cases D <;> decide +kernel))
        (.choiceOk hk)))))))))
    simpa [elementNode, Tag.special?] using this
  | fragment =>
    have hk := mt_ref (n := 129) (b := rule129) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_known (Γ := Γ) hs (by cases D <;> decide +kernel)) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by cases D <;> decide +kernel))
        (.choiceNext (f 120 (by cases D <;> decide +kernel))
        (.choiceNext (f 121 (by cases D <;> decide +kernel))
        (.choiceNext (f 122 (by cases D <;> decide +kernel))
        (.choiceNext (f 123 (by cases D <;> decide +kernel))
        (.choiceNext (f 124 (by cases D <;> decide +kernel))
        (.choiceNext (f 127 (by cases D <;> decide +kernel))
        (.choiceNext (f 128 (by cases D <;> decide +kernel))
        (.choiceOk hk))))))))))
    simpa [elementNode, Tag.special?] using this

/-- The parse tree of the source text (sec-grammar-notation-goal). -/
def rootNode (t : Tag) (e : Nat) (ncs : Forest) (it : PNode) : PNode :=
  .node NT.Component 0 (e + 2) [.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]]

theorem mt_component (t : Tag) {j e : Nat} {it : PNode} (hs : Agrees (t.known D) S X 0)
    (hi : ∀ Γ, MatchT grammar S X (.ref NT.StartTagItem) t.item Γ (some (j, Γ, [it])))
    (hw : WsRun S j e) (ht : Agrees tail S X e) :
    ∃ ncs, MatchT grammar S X (.ref goal) 0 [] (some (e + 2, [], [rootNode t e ncs it])) := by
  obtain ⟨ncs, he⟩ := mt_element (Γ := []) t hs hi hw ht
  have f : ∀ k, (k = 9 ∨ k = 13 ∨ k = 7 ∨ k = 17 ∨ k = 18) →
      MatchT grammar S X (.ref k) 0 [] none := by
    intro k hk
    refine fails (o := 0) (n := F) hs ?_ []
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases t <;> cases D <;> decide +kernel
  have h16 := mt_ref (n := 16) (b := rule16) (by decide +kernel) (by decide +kernel)
    (.choiceNext (f 17 (by simp)) (.choiceNext (f 18 (by simp)) (.choiceOk he)))
  have hend : MatchT grammar S X (.choice (.ref 9) (.choice (.ref 13) (.seq (.not (.ref 7)) (.ref 16))))
      (e + 2) [] none := fails (o := 2) (n := F) ht (by decide +kernel) []
  refine ⟨ncs, ?_⟩
  have := mt_ref (n := goal) (b := rule6) (by decide +kernel) (by decide +kernel)
    (.starStep (.choiceNext (f 9 (by simp)) (.choiceNext (f 13 (by simp))
      (.seqOk (.not (f 7 (by simp))) h16))) (.starDone hend))
  simpa [rootNode, goal] using this
end

/-- The parse forest of the interpreter is that of Match (sec-grammar-notation-goal). -/
theorem parseForest_of {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    {ts : Forest} (h : MatchT grammar S X (.ref goal) 0 [] (some (S.size, [], ts))) :
    parseForest S X = some ts := by
  have hf := interp_fuel S X hX goal_lt (Nat.zero_le _) [] (Nat.le_refl _)
  generalize hI : interp grammar S X (fuel S.size) (.ref goal) 0 [] = I at hf
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hf
  obtain rfl := (interp_sound hI).det h
  simp [parseForest, hI, forestOf]

/-- The element of the abstract syntax. -/
def elementOf (t : Tag) (e : Nat) (d : AttrItem) : Element :=
  { form := t.form, name := t.name, nameSpan := ⟨1, t.nameEnd⟩, attributes := [d], children := [],
    ending := .selfClosing, span := ⟨0, e + 2⟩ }

/-- The component of the abstract syntax. -/
def componentOf (C : Build.Ctx) (t : Tag) (e : Nat) (d : AttrItem) : Component :=
  { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [], options := [],
    fragment := [.element (elementOf t e d)] }

theorem element_regular (C : Build.Ctx) {i j : Nat} {cs : Forest}
    (h : Ok (.node NT.RegularElement i j cs)) :
    element C (.node NT.RegularElement i j cs) h = tagged C (.node NT.RegularElement i j cs) h .regular := by
  rw [element]; rfl

theorem element_component (C : Build.Ctx) {i j : Nat} {cs : Forest}
    (h : Ok (.node NT.ComponentElement i j cs)) :
    element C (.node NT.ComponentElement i j cs) h =
      tagged C (.node NT.ComponentElement i j cs) h .component := by
  rw [element]; rfl

/-- An element that ends with `/>` (sec-self-closing-tags). -/
theorem tagged_selfClosing (C : Build.Ctx) {n i j a b e : Nat} {ncs scs : Forest} (f : ElementForm)
    (h : Ok (.node n i j [.node NT.ElementName a b ncs, .node NT.StartTag b e scs]))
    (hs : Ok (.node NT.StartTag b e scs)) (he : C.startsWith e "/>" = true) :
    tagged C (.node n i j [.node NT.ElementName a b ncs, .node NT.StartTag b e scs]) h f =
      { form := f, name := C.str a b, nameSpan := ⟨a, b⟩,
        attributes := startTag C (.node NT.StartTag b e scs) hs, children := [],
        ending := .selfClosing, span := ⟨i, j⟩ } := by
  rw [tagged]
  exact ite_eq_left he

theorem known_name {D : Dir} (t : Tag) {S : Array Nat} {X : Ext} (hs : Agrees (t.known D) S X 0) :
    (S.extract 1 t.nameEnd).toList = t.cps := by
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList, Array.getElem?_extract]
  have hlen : (t.start D).length = t.cps.length + 3 := by simp [Tag.start]
  by_cases hk : k < t.cps.length
  · have h0 : (t.start D)[1 + k]? = t.cps[k]? := by
      simp only [Tag.start, List.cons_append, Nat.add_comm 1 k, List.getElem?_cons_succ]
      rw [List.getElem?_append_left hk]
    have h1 := hs.cps (1 + k) t.cps[k]? (by
      have : 1 + k < (t.known D).cps.length := by
        change 1 + k < (t.start D).length; omega
      unfold Known.at?; rw [ite_eq_left this]; exact congrArg some h0)
    rw [Nat.zero_add] at h1
    have h3 : 1 + k < S.size := by
      have h2 : t.cps[k]?.isSome := by simpa using hk
      rw [← h1] at h2; simpa using h2
    have h4 : k < min t.nameEnd S.size - 1 := by unfold Tag.nameEnd; omega
    simp [h1, h4]
  · have h4 : ¬ k < min t.nameEnd S.size - 1 := by unfold Tag.nameEnd; omega
    rw [ite_eq_right h4, List.getElem?_eq_none (by omega)]

theorem element_special (C : Build.Ctx) {k i j : Nat} {cs : Forest}
    (hk : k ∈ [NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody, NT.SvelteElement,
      NT.SvelteComponent, NT.SvelteSelf, NT.SvelteFragment])
    (h : Ok (.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j cs]])) :
    element C (.node NT.SpecialElement i j [.node k i j [.node NT.SpecialElementTag i j cs]]) h =
      tagged C (.node NT.SpecialElementTag i j cs)
        (child_ok (child_ok h List.mem_cons_self) List.mem_cons_self) (.special (specialKind k)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [element]; rfl)

/-- **legacy.on.syntax and legacy.let.syntax, for whole components** (notation.grammar.whole-input,
    sec-grammar-notation-abstract-syntax): a source text `<tag D />`, with one white
    space code point before the directive `D` (`on:` or `let:`) and any white space after it, is accepted, and
    its abstract syntax is the component whose template is that element with the directive of `D`.
    With `item_unquoted`, `item_quoted` and `item_shorthand` this holds for every directive text,
    every expression and all white space of the production. -/
theorem dir_component (D : Dir) (t : Tag) (C : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X)
    {j e : Nat} {d : AttrItem} (hs : Agrees (t.known D) C.S X 0) (hi : ItemAt C X t.item j d)
    (hw : WsRun C.S j e) (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62)
    (hsize : C.S.size = e + 2) :
    construct C X = some (componentOf C t e d) := by
  have ht : Agrees tail C.S X e := by
    refine ⟨fun o c h => ?_, fun x o r h => by cases h⟩
    match o, h with
    | 0, h => cases h; exact h47
    | 1, h => cases h; exact h62
    | 2, h => cases h; simp [hsize]
    | o + 3, h =>
      have h1 : ¬ o + 3 < 2 := by omega
      have h2 : ¬ (o + 3 = 2 ∧ true = true) := by omega
      have h' : (if o + 3 < 2 then some ([47, 62] : List Nat)[o + 3]?
        else if o + 3 = 2 ∧ true = true then some none else none) = some c := h
      rw [ite_eq_right h1, ite_eq_right h2] at h'
      cases h'
  obtain ⟨it, hany, hok, hd⟩ := hi
  obtain ⟨ncs, hc⟩ := mt_component t hs hany hw ht
  have hp := parseForest_of hX (hsize ▸ hc)
  have hroot : Ok (rootNode t e ncs it) :=
    completeL_mem (MatchT.complete reqs_sound hc rfl) _ List.mem_cons_self
  unfold construct
  rw [hp]
  have hbuild : build C [rootNode t e ncs it] = some (component C (rootNode t e ncs it) hroot) := by
    unfold build; exact dite_eq_left hroot
  refine hbuild.trans (congrArg some ?_)
  unfold rootNode at hroot ⊢
  have hnode := child_ok hroot List.mem_cons_self
  have helem := child_ok hnode List.mem_cons_self
  have htag := child_ok helem List.mem_cons_self
  have e1 : node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]) hnode =
      inner C (.node NT.Element 0 (e + 2) [elementNode t e ncs it]) helem := by
    rw [node]; rfl
  have e2 : inner C (.node NT.Element 0 (e + 2) [elementNode t e ncs it]) helem =
      .element (element C (elementNode t e ncs it) htag) := by
    cases t <;> (rw [inner]; rfl)
  have hit : (∃ i j cs, it = .node NT.StartTagItem i j cs) := by
    obtain ⟨cs, h⟩ := MatchT.ref_forest (hany []) (by decide +kernel) rfl
    cases h; exact ⟨_, _, _, rfl⟩
  have e4 : ∀ hstag : Ok (.node NT.StartTag t.nameEnd e [it]),
      startTag C (.node NT.StartTag t.nameEnd e [it]) hstag = [d] := by
    intro hstag
    obtain ⟨a, b, cs, rfl⟩ := hit
    have : startTag C (.node NT.StartTag t.nameEnd e [.node NT.StartTagItem a b cs]) hstag =
        [attrItem C (.node NT.StartTagItem a b cs) hok].filterMap id := rfl
    rw [this, hd]; rfl
  have h2 : C.startsWith e "/>" = true := by
    have : stringToCps "/>" = [47, 62] := by decide +kernel
    simp [Ctx.startsWith, this, litAt, h47, h62]
  have hname : C.str 1 t.nameEnd = t.name := by
    unfold Ctx.str Ctx.cps
    rw [known_name t hs]
    cases t <;> cases D <;> decide +kernel
  have e5 : element C (elementNode t e ncs it) htag = elementOf t e d := by
    have h5 : ∀ (n : Nat) (h : Ok (.node n 0 (e + 2)
        [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e [it]])),
        tagged C (.node n 0 (e + 2)
          [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e [it]]) h t.form =
        elementOf t e d := by
      intro n h
      have hstag : Ok (.node NT.StartTag t.nameEnd e [it]) :=
        child_ok h (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [tagged_selfClosing C _ h hstag h2, hname, e4]; rfl
    cases t with
    | input => exact (element_regular C htag).trans (h5 _ htag)
    | component => exact (element_component C htag).trans (h5 _ htag)
    | _ => exact (element_special C (by decide) htag).trans (h5 _ _)
  have e6 : component C (.node NT.Component 0 (e + 2)
      [.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]]) hroot =
      { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [],
        options := [node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]) hnode].filterMap
          fun | .element e => if e.form == .options then some e else none
              | _ => none,
        fragment := [node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]) hnode].filter
          (!isOptions ·) } := rfl
  rw [e6, e1, e2, e5]
  cases t <;> rfl

end SvelteSyntax.Pkg91AnnexBLegacy01
