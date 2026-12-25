/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: whole source texts whose start
  tag has any list of items.

  `items_component` proves that the construction of the abstract syntax succeeds on `<tag D ... />`
  for each kind of element that use.syntax, class.syntax, style.syntax and attach.syntax list, for
  every list of items (attributes, directives, attach tags) with any white space between them, and
  gives the component whose only node is that element with these items in source order
  (notation.grammar.whole-input). See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg14ElementDirectives02
import SvelteSyntax.Pkg91AnnexBLegacy01Doc

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteSyntax SvelteCore Generated Build Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run Known Agrees known known_sound fails matches_ref mt_ref mt_ws mt_lit_some
  mt_lit_none litAt_one ItemAt Tag tail F parseForest_of element_regular element_component
  element_special tagged_selfClosing)

/-- What is known of the start of the source text: `<`, the tag name and a space. For `<input ` and
    `<C ` the answers of the Unicode external nonterminals on the letters of the name and on the
    space after it are known. -/
def startOf (t : Tag) : Known where
  cps := 60 :: t.cps ++ [32]
  ends := false
  ext := match t with
    | .input => fun x o => if o = 1 ∧ x = .unicodeUppercaseLetter then some none
        else if o = 1 ∧ x = .unicodeIDStart then some (some 2)
        else if x = .unicodeIDContinue then
          (if 2 ≤ o ∧ o < 6 then some (some (o + 1)) else if o = 6 then some none else none) else none
    | .component => fun x o => if o = 1 ∧ x = .unicodeUppercaseLetter then some (some 2)
        else if o = 2 ∧ x = .unicodeIDContinue then some none else none
    | _ => fun _ _ => none

/-- The items of a start tag (sec-attributes-syntax): `(_ StartTagItem)*`. -/
def itemsExpr : Expr := .star (.seq (.ref 0) (.ref NT.StartTagItem))

/-- The items `ds` of a start tag on `S[p, e)` (sec-attributes-syntax), in source order, with any
    white space (also none) before each of them and after the last one. -/
inductive Items (C : Build.Ctx) (X : Ext) : Nat → Nat → List AttrItem → Prop
  | nil {p e : Nat} : WsRun C.S p e → Items C X p e []
  | cons {p i j e : Nat} {d : AttrItem} {ds : List AttrItem} : WsRun C.S p i → ItemAt C X i j d →
      Items C X j e ds → Items C X p e (d :: ds)

/-- The nodes of the items, and what the construction gives for them. -/
inductive Built (C : Build.Ctx) : Forest → List AttrItem → Prop
  | nil : Built C [] []
  | cons {i j : Nat} {cs its : Forest} {d : AttrItem} {ds : List AttrItem}
      (h : Ok (.node NT.StartTagItem i j cs)) :
      attrItem C (.node NT.StartTagItem i j cs) h = some d → Built C its ds →
      Built C (.node NT.StartTagItem i j cs :: its) (d :: ds)

section
variable {S : Array Nat} {X : Ext}

/-- The start tag of the element (sec-attributes-syntax). -/
theorem mt_startTag {p q e : Nat} {Γ : Env} {its : Forest}
    (hi : MatchT grammar S X itemsExpr p Γ (some (q, Γ, its))) (hw : WsRun S q e) :
    MatchT grammar S X (.ref NT.StartTag) p Γ (some (e, Γ, [.node NT.StartTag p e its])) := by
  have := mt_ref (n := NT.StartTag) (b := rule55) (by decide +kernel) (by decide +kernel)
    (.seqOk hi (mt_ws Γ hw))
  simpa using this

/-- Match of the items of a start tag that ends with `/>`. -/
theorem items_built {C : Build.Ctx} {p e : Nat} {ds : List AttrItem} (h : Items C X p e ds)
    (ht : Agrees tail C.S X e) : ∃ q its, (∀ Γ, MatchT grammar C.S X itemsExpr p Γ (some (q, Γ, its))) ∧
      WsRun C.S q e ∧ Built C its ds := by
  induction h with
  | nil hw =>
    refine ⟨_, [], fun Γ => ?_, hw, .nil⟩
    have h0 : MatchT grammar C.S X (.ref NT.StartTagItem) _ Γ none :=
      fails (o := 0) (n := F) ht (by decide +kernel) Γ
    exact .starDone (by simpa using MatchT.seqOk (mt_ws Γ hw) h0)
  | cons hw hi _ ih =>
    obtain ⟨q, its, h1, h2, h3⟩ := ih ht
    obtain ⟨t, h4, h5, h6⟩ := hi
    obtain ⟨cs, h⟩ := MatchT.ref_forest (h4 []) (by decide +kernel) rfl
    cases h
    exact ⟨q, _, fun Γ => by simpa [itemsExpr] using MatchT.starStep (.seqOk (mt_ws Γ hw) (h4 Γ)) (h1 Γ), h2, .cons h5 h6 h3⟩

/-- The items of the `StartTag` node are the items of the text, in source order. -/
theorem startTag_built {C : Build.Ctx} {its : Forest} {ds : List AttrItem} (h : Built C its ds)
    {p e : Nat} (ho : Ok (.node NT.StartTag p e its)) :
    startTag C (.node NT.StartTag p e its) ho = ds := by
  let g : PNode → Option AttrItem := fun t => if h : Ok t then attrItem C t h else none
  have h1 : startTag C (.node NT.StartTag p e its) ho =
      ((picks [.nt NT.StartTagItem] its).map (·.1)).filterMap g := by
    rw [List.filterMap_map]
    unfold startTag
    refine congrArg (fun f => List.filterMap f _) (funext fun c => ?_)
    exact (dite_eq_left (child_ok ho c.2.1)).symm
  rw [h1, picks_val]
  clear h1 ho
  induction h with
  | nil => rfl
  | cons ho hd _ ih =>
    rw [List.filter_cons, ite_eq_left (by rfl), List.filterMap_cons_some (b := _) ?_, ih]
    exact (dite_eq_left ho).trans hd

/-- The names of `RegularElementVoidName`, from the generated production. -/
def voidNames : Expr :=
  match rule26 with
  | .seq a _ => a
  | e => e

/-- The node of the element. -/
def elementNode (t : Tag) (e : Nat) (ncs : Forest) (its : Forest) : PNode :=
  let cs := [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e its]
  match t.special? with
  | some k => .node NT.SpecialElement 0 (e + 2) [.node k 0 (e + 2) [.node NT.SpecialElementTag 0 (e + 2) cs]]
  | none => .node (if t = .input then NT.RegularElement else NT.ComponentElement) 0 (e + 2) cs

/-- `ElementNameEnd` matches where white space follows (sec-elements-syntax). -/
theorem mt_nameEnd {p : Nat} (Γ : Env) (h : WsAt S p) :
    ∃ r, MatchT grammar S X (.ref NT.ElementNameEnd) p Γ (some r) := by
  obtain ⟨j, hj⟩ := Pkg91AnnexBLegacy01.ws_run_exists S p
  exact ⟨_, mt_ref (b := rule23) (by decide +kernel) (by decide +kernel)
    (.choiceOk (mt_ws1 Γ hj (hj.lt_iff.mpr h)))⟩

/-- A lookahead for a known part followed by `ElementNameEnd`, before white space. -/
theorem and_end {K : Known} (hag : Agrees K S X 0) {a : Expr} {p : Nat} (Γ : Env)
    (h : known grammar K F a 0 = some (some p)) (hw : WsAt S p) :
    MatchT grammar S X (.and (.seq a (.ref NT.ElementNameEnd))) 0 Γ (some (0, Γ, [])) := by
  obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hag F a 0 (some p) h Γ
  obtain ⟨Γ₁, ts, rfl⟩ := Pkg91AnnexBLegacy01.ends_some hve
  simp only [Nat.zero_add] at hv
  obtain ⟨r, hr⟩ := mt_nameEnd (X := X) Γ₁ hw
  exact .and (.seqOk hv hr)

/-- The element `<tag ... />` (sec-elements-syntax, sec-special-elements-syntax-grammar). -/
theorem mt_element (t : Tag) {q e : Nat} {Γ : Env} {its : Forest} (hs : Agrees (startOf t) S X 0)
    (hi : ∀ Γ, MatchT grammar S X itemsExpr t.nameEnd Γ (some (q, Γ, its)))
    (hw : WsRun S q e) (ht : Agrees tail S X e) :
    ∃ ncs, MatchT grammar S X (.ref NT.Element) 0 Γ
      (some (e + 2, Γ, [.node NT.Element 0 (e + 2) [elementNode t e ncs its]])) := by
  have h14 : MatchT grammar S X (.ref 14) 0 Γ none :=
    fails (o := 0) (n := F) hs (by cases t <;> decide +kernel) Γ
  have hlt : ∀ Γ, MatchT grammar S X (.lit [60] false) 0 Γ (some (1, Γ, [])) := fun Γ =>
    mt_lit_some Γ (litAt_one.mpr (by simpa using hs.cps 0 (some 60) (by cases t <;> decide)))
  have h47 : S[e]? = some 47 := by simpa using ht.cps 0 (some 47) (by decide)
  have h62 : S[e + 1]? = some 62 := ht.cps 1 (some 62) (by decide)
  obtain ⟨ncs, hn⟩ := matches_ref (o := 1) (o' := t.nameEnd) (n := F) (k := NT.ElementName) hs
    (by cases t <;> decide +kernel) (by decide +kernel) Γ
  simp only [Nat.zero_add] at hn
  have hsp : WsAt S t.nameEnd :=
    ⟨32, by simpa using hs.cps t.nameEnd (some 32) (by cases t <;> decide), .space⟩
  have hst := fun Γ => mt_startTag (hi Γ) hw
  have hcap := MatchT.capture (x := 0) hn
  have hgt : litAt S false [47, 62] e = true := by simp [litAt, h47, h62]
  have h126 := mt_ref (n := NT.SpecialElementTag) (b := rule126) (by decide +kernel) (by decide +kernel)
    (.seqOk (hlt Γ) (.seqOk hcap (.seqOk (hst _) (.choiceOk (mt_lit_some _ hgt)))))
  have h118 : t.special? = none → MatchT grammar S X (.ref 118) 0 Γ none := fun h =>
    fails (o := 0) (n := F) hs (by cases t <;> first | (cases h; done) | decide +kernel) Γ
  have f : ∀ k, known grammar (startOf t) F (.ref k) 0 = some none →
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
    have h117 : MatchT grammar S X (.ref 117) 0 Γ none := f 117 (by decide +kernel)
    have hv' : MatchT grammar S X (.and (.seq (.lit [60] false) (.ref 26))) 0 Γ (some (0, Γ, [])) := by
      obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hs F voidNames 1 (some 6) (by decide +kernel) Γ
      obtain ⟨Γ₁, ts, rfl⟩ := Pkg91AnnexBLegacy01.ends_some hve
      obtain ⟨r, hr⟩ := mt_nameEnd (X := X) (p := 0 + 6) Γ₁ (by simpa [Tag.nameEnd, Tag.cps] using hsp)
      exact .and (.seqOk (hlt Γ) (mt_ref (b := rule26) (by decide +kernel) (by decide +kernel) (.seqOk hv hr)))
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
    have hv' : MatchT grammar S X (.and (.ref 29)) 1 Γ (some (1, Γ, [])) := by
      obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hs F (.ext .unicodeUppercaseLetter) 1 (some 2)
        (by decide +kernel) Γ
      obtain ⟨Γ₁, ts, rfl⟩ := Pkg91AnnexBLegacy01.ends_some hve
      obtain ⟨r, hv2, hve⟩ := known_sound (g := grammar) hs F (.star (.choice (.ref 30) (.lit [46] false))) 2
        (some 2) (by decide +kernel) Γ₁
      obtain ⟨Γ₂, ts, rfl⟩ := Pkg91AnnexBLegacy01.ends_some hve
      obtain ⟨r, hr⟩ := mt_nameEnd (X := X) (p := 0 + 2) Γ₂ (by simpa [Tag.nameEnd, Tag.cps] using hsp)
      exact .and (mt_ref (b := rule29) (by decide +kernel) (by decide +kernel)
        (.choiceOk (.seqOk hv (.seqOk hv2 hr))))
    have h117 := mt_ref (n := 117) (b := rule117) (by decide +kernel) (by decide +kernel)
      (.seqOk (hlt Γ) (.seqOk hv' (.seqOk hcap (.seqOk (hst _) (.choiceOk (mt_lit_some _ hgt))))))
    have := mt_ref (n := NT.Element) (b := rule21) (by decide +kernel) (by decide +kernel)
      (.choiceNext h14 (.choiceNext (h118 rfl) (.choiceOk h117)))
    simpa [elementNode, Tag.special?] using this
  | window =>
    have hk := mt_ref (n := 120) (b := rule120) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceOk hk)))
    simpa [elementNode, Tag.special?] using this
  | document =>
    have hk := mt_ref (n := 121) (b := rule121) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceNext (f 120 (by decide +kernel))
        (.choiceOk hk))))
    simpa [elementNode, Tag.special?] using this
  | body =>
    have hk := mt_ref (n := 122) (b := rule122) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceNext (f 120 (by decide +kernel))
        (.choiceNext (f 121 (by decide +kernel))
        (.choiceOk hk)))))
    simpa [elementNode, Tag.special?] using this
  | element =>
    have hk := mt_ref (n := 123) (b := rule123) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceNext (f 120 (by decide +kernel))
        (.choiceNext (f 121 (by decide +kernel))
        (.choiceNext (f 122 (by decide +kernel))
        (.choiceOk hk))))))
    simpa [elementNode, Tag.special?] using this
  | svelteComponent =>
    have hk := mt_ref (n := 127) (b := rule127) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceNext (f 120 (by decide +kernel))
        (.choiceNext (f 121 (by decide +kernel))
        (.choiceNext (f 122 (by decide +kernel))
        (.choiceNext (f 123 (by decide +kernel))
        (.choiceNext (f 124 (by decide +kernel))
        (.choiceOk hk))))))))
    simpa [elementNode, Tag.special?] using this
  | self =>
    have hk := mt_ref (n := 128) (b := rule128) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceNext (f 120 (by decide +kernel))
        (.choiceNext (f 121 (by decide +kernel))
        (.choiceNext (f 122 (by decide +kernel))
        (.choiceNext (f 123 (by decide +kernel))
        (.choiceNext (f 124 (by decide +kernel))
        (.choiceNext (f 127 (by decide +kernel))
        (.choiceOk hk)))))))))
    simpa [elementNode, Tag.special?] using this
  | fragment =>
    have hk := mt_ref (n := 129) (b := rule129) (by decide +kernel) (by decide +kernel)
      (.seqOk (and_end (Γ := Γ) hs (by decide +kernel) hsp) h126)
    have := fin (mt_ref (n := 118) (b := rule118) (by decide +kernel) (by decide +kernel)
      (.choiceNext (f 119 (by decide +kernel))
        (.choiceNext (f 120 (by decide +kernel))
        (.choiceNext (f 121 (by decide +kernel))
        (.choiceNext (f 122 (by decide +kernel))
        (.choiceNext (f 123 (by decide +kernel))
        (.choiceNext (f 124 (by decide +kernel))
        (.choiceNext (f 127 (by decide +kernel))
        (.choiceNext (f 128 (by decide +kernel))
        (.choiceOk hk))))))))))
    simpa [elementNode, Tag.special?] using this

/-- The parse tree of the source text (sec-grammar-notation-goal). -/
def rootNode (t : Tag) (e : Nat) (ncs : Forest) (its : Forest) : PNode :=
  .node NT.Component 0 (e + 2) [.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs its]]]

theorem mt_component (t : Tag) {q e : Nat} {its : Forest} (hs : Agrees (startOf t) S X 0)
    (hi : ∀ Γ, MatchT grammar S X itemsExpr t.nameEnd Γ (some (q, Γ, its)))
    (hw : WsRun S q e) (ht : Agrees tail S X e) :
    ∃ ncs, MatchT grammar S X (.ref goal) 0 [] (some (e + 2, [], [rootNode t e ncs its])) := by
  obtain ⟨ncs, he⟩ := mt_element (Γ := []) t hs hi hw ht
  have f : ∀ k, (k = 9 ∨ k = 13 ∨ k = 7 ∨ k = 17 ∨ k = 18) →
      MatchT grammar S X (.ref k) 0 [] none := by
    intro k hk
    refine fails (o := 0) (n := F) hs ?_ []
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases t <;> decide +kernel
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


/-- The element of the abstract syntax. -/
def elementOf (t : Tag) (e : Nat) (ds : List AttrItem) : Element :=
  { form := t.form, name := t.name, nameSpan := ⟨1, t.nameEnd⟩, attributes := ds, children := [],
    ending := .selfClosing, span := ⟨0, e + 2⟩ }

/-- The component of the abstract syntax. -/
def componentOf (C : Build.Ctx) (t : Tag) (e : Nat) (ds : List AttrItem) : Component :=
  { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [], options := [],
    fragment := [.element (elementOf t e ds)] }

theorem known_name (t : Tag) {S : Array Nat} {X : Ext} (hs : Agrees (startOf t) S X 0) :
    (S.extract 1 t.nameEnd).toList = t.cps := by
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList, Array.getElem?_extract]
  have hlen : (60 :: t.cps ++ [32]).length = t.cps.length + 2 := by simp
  by_cases hk : k < t.cps.length
  · have h0 : (60 :: t.cps ++ [32])[1 + k]? = t.cps[k]? := by
      simp only [List.cons_append, Nat.add_comm 1 k, List.getElem?_cons_succ]
      rw [List.getElem?_append_left hk]
    have h1 := hs.cps (1 + k) t.cps[k]? (by
      have : 1 + k < (startOf t).cps.length := by
        change 1 + k < (60 :: t.cps ++ [32]).length; omega
      unfold Known.at?; rw [ite_eq_left this]; exact congrArg some h0)
    rw [Nat.zero_add] at h1
    have h3 : 1 + k < S.size := by
      have h2 : t.cps[k]?.isSome := by simpa using hk
      rw [← h1] at h2; simpa using h2
    have h4 : k < min t.nameEnd S.size - 1 := by unfold Tag.nameEnd; omega
    simp [h1, h4]
  · have h4 : ¬ k < min t.nameEnd S.size - 1 := by unfold Tag.nameEnd; omega
    rw [ite_eq_right h4, List.getElem?_eq_none (by omega)]

/-- **use.syntax, class.syntax, style.syntax and attach.syntax, for whole components**
    (notation.grammar.whole-input, sec-grammar-notation-abstract-syntax): a source text
    `<tag D ... />` with any list of items is accepted, and its abstract syntax is the component
    whose template is that element with these items in source order. `tag` is a regular element,
    `svelte:element`, `svelte:window`, `svelte:document`, `svelte:body`, a component or
    `svelte:component` (or `svelte:self` or `svelte:fragment`). With `dir_accepted` and
    `attach_accepted`, whose conclusions are items, this holds for every directive and attach tag
    that the productions match, among any other items. -/
theorem items_component (t : Tag) (C : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X)
    {e : Nat} {ds : List AttrItem} (hs : Agrees (startOf t) C.S X 0) (hi : Items C X t.nameEnd e ds)
    (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62)
    (hsize : C.S.size = e + 2) :
    construct C X = some (componentOf C t e ds) := by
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
  obtain ⟨q, its, hany, hw, hb⟩ := items_built hi ht
  obtain ⟨ncs, hc⟩ := mt_component t hs hany hw ht
  have hp := parseForest_of hX (hsize ▸ hc)
  have hroot : Ok (rootNode t e ncs its) :=
    completeL_mem (MatchT.complete reqs_sound hc rfl) _ List.mem_cons_self
  unfold construct
  rw [hp]
  have hbuild : build C [rootNode t e ncs its] = some (component C (rootNode t e ncs its) hroot) := by
    unfold build; exact dite_eq_left hroot
  refine hbuild.trans (congrArg some ?_)
  unfold rootNode at hroot ⊢
  have hnode := child_ok hroot List.mem_cons_self
  have helem := child_ok hnode List.mem_cons_self
  have htag := child_ok helem List.mem_cons_self
  have e1 : node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs its]]) hnode =
      inner C (.node NT.Element 0 (e + 2) [elementNode t e ncs its]) helem := by
    rw [node]; rfl
  have e2 : inner C (.node NT.Element 0 (e + 2) [elementNode t e ncs its]) helem =
      .element (element C (elementNode t e ncs its) htag) := by
    cases t <;> (rw [inner]; rfl)
  have e4 : ∀ hstag : Ok (.node NT.StartTag t.nameEnd e its),
      startTag C (.node NT.StartTag t.nameEnd e its) hstag = ds := startTag_built hb
  have h2 : C.startsWith e "/>" = true := by
    have : stringToCps "/>" = [47, 62] := by decide +kernel
    simp [Ctx.startsWith, this, litAt, h47, h62]
  have hname : C.str 1 t.nameEnd = t.name := by
    unfold Ctx.str Ctx.cps
    rw [known_name t hs]
    cases t <;> decide +kernel
  have e5 : element C (elementNode t e ncs its) htag = elementOf t e ds := by
    have h5 : ∀ (n : Nat) (h : Ok (.node n 0 (e + 2)
        [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e its])),
        tagged C (.node n 0 (e + 2)
          [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e its]) h t.form =
        elementOf t e ds := by
      intro n h
      have hstag : Ok (.node NT.StartTag t.nameEnd e its) :=
        child_ok h (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [tagged_selfClosing C _ h hstag h2, hname, e4]; rfl
    cases t with
    | input => exact (element_regular C htag).trans (h5 _ htag)
    | component => exact (element_component C htag).trans (h5 _ htag)
    | _ => exact (element_special C (by decide) htag).trans (h5 _ _)
  have e6 : component C (.node NT.Component 0 (e + 2)
      [.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs its]]]) hroot =
      { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [],
        options := [node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs its]]) hnode].filterMap
          fun | .element e => if e.form == .options then some e else none
              | _ => none,
        fragment := [node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs its]]) hnode].filter
          (!isOptions ·) } := rfl
  rw [e6, e1, e2, e5]
  cases t <;> rfl


end SvelteSyntax.Pkg14ElementDirectives02
