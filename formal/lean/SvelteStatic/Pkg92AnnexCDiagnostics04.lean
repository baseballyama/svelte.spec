/-
  Annex D.3 (SvelteStatic): the rules on the content of an element and on the `autocomplete`
  attribute (sec-a11y-hascontent, sec-a11y-haslabelable, sec-a11y-isvalidautocomplete,
  sec-a11y-element-specific-checks; package 92-annex-c-diagnostics-04).

  The three abstract operations are described here without the functions of the model:
  HasAccessibleContent by the ways in which one child counts as content (`Counts`),
  HasLabelableDescendant by the descendants of a node (`ChildOf`, `Descendant`), and
  IsValidAutocomplete by the shape of the whole list of tokens (`Autofill`), not by steps that
  remove its first element. The functions of the model decide these descriptions, and each
  requirement is one theorem `OncePerElement code P` (SvelteStatic/Pkg92AnnexCDiagnostics02.lean)
  about `elementWarnings` and `a11yCheck`, the function of the subcommand `a11y`.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics03

namespace SvelteStatic.Pkg92AnnexCDiagnostics04

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02 SvelteStatic.Pkg92AnnexCDiagnostics03

/-! ## HasAccessibleContent (sec-a11y-hascontent) -/

/-- A regular element (sec-classifyelement: neither a legacy `slot` element nor the `title` element
    of `svelte:head`, by its ancestors `anc`; `RegularAnc`) or a `svelte:element`. -/
def RegularOrDynamic (anc : List Anc) (e : Element) : Prop :=
  RegularAnc (.element e.form e.name (attrNames e.attributes)) anc e.name ∨
    e.form = .special .element

/-- An attribute of the start tag, of any kind and with any value, has the name `n`. -/
def TagHas (e : Element) (n : String) : Prop :=
  ∃ a, AttrItem.attribute a ∈ e.attributes ∧ a.name = n

/-- The child `c`, whose ancestors are `anc`, counts as content (sec-a11y-hascontent, the cases in
    which step 1 returns true for `c`):
    - `text`: a text node that is not empty after `String.prototype.trim` (step a);
    - `other`: anything that is neither a text node nor a regular element nor a `svelte:element`:
      a comment, a tag, a block, a component, another special element, a legacy `slot` element;
    - `img`, `selectedcontent`: such an element without `popover` (steps b.ii and b.iii);
    - `inside`: a regular element or a `svelte:element` without `popover`, a child of which counts
      as content (step b.iv). -/
inductive Counts (orc : JsText) : List Anc → Node → Prop where
  | text {anc : List Anc} {t : Text} : orc.trim t.data ≠ "" → Counts orc anc (.text t)
  | other {anc : List Anc} {c : Node} : (∀ t, c ≠ .text t) →
      (∀ e, c = .element e → ¬RegularOrDynamic anc e) → Counts orc anc c
  | img {anc : List Anc} {e : Element} : RegularOrDynamic anc e → ¬TagHas e "popover" →
      Elem.tag ⟨e, anc⟩ = "img" → TagHas e "alt" → Counts orc anc (.element e)
  | selectedcontent {anc : List Anc} {e : Element} : RegularOrDynamic anc e →
      ¬TagHas e "popover" → Elem.tag ⟨e, anc⟩ = "selectedcontent" → Counts orc anc (.element e)
  | inside {anc : List Anc} {e : Element} {c : Node} : RegularOrDynamic anc e →
      ¬TagHas e "popover" → c ∈ e.children → Counts orc (childAnc e anc) c →
      Counts orc anc (.element e)

/-- HasAccessibleContent(E) (sec-a11y-hascontent): some child of `E` counts as content. -/
def HasContent (orc : JsText) (E : Elem) : Prop :=
  ∃ c ∈ E.e.children, Counts orc (childAnc E.e E.anc) c

theorem tagHas_iff (e : Element) (n : String) : itemsHave e.attributes n = true ↔ TagHas e n := by
  simp only [itemsHave, List.any_eq_true, TagHas]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» a => exact ⟨a, hi, by simpa using h⟩
    | _ => cases h
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ha, by simpa using h⟩

theorem special_beq (e : Element) :
    (e.form == .special .element) = true ↔ e.form = .special .element := by
  exact dynamic_iff ⟨e, []⟩

theorem regular_beq (f : ElementForm) : (f == .regular) = true ↔ f = .regular := by
  cases f with
  | special k => simp; rfl
  | _ => simp <;> rfl

theorem component_beq (f : ElementForm) : (f == .component) = true ↔ f = .component := by
  cases f with
  | special k => simp; rfl
  | _ => simp <;> rfl

/-- The classification of the model is `RegularOrDynamic`. -/
theorem regularOrDynamic_iff (anc : List Anc) (e : Element) :
    (isRegular anc e || e.form == .special .element) = true ↔ RegularOrDynamic anc e := by
  rw [Bool.or_eq_true, special_beq]
  unfold RegularOrDynamic
  refine or_congr ?_ Iff.rfl
  unfold isRegular Ctx.isSlotElement Ctx.isTitleElement
  by_cases hf : e.form = .regular
  · rw [hf, regularAnc_elem]
    have : ((ElementForm.regular == ElementForm.regular) = true) := rfl
    simp only [this, Bool.true_and, true_and]
    cases (e.name == "slot" && !(Ctx.enclosing anc).1) <;>
      cases (e.name == "title" && (Ctx.enclosing anc).2) <;> simp
  · have h : (e.form == .regular) = false := by
      rw [← Bool.not_eq_true, regular_beq]; exact hf
    simp only [h, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨⟨_, h'⟩, _⟩
    simp only [Anc.element.injEq] at h'
    exact hf h'.1

theorem contentNodes_iff (orc : JsText) (anc : List Anc) (ns : List Node) :
    contentNodes orc anc ns = true ↔ ∃ c ∈ ns, contentNode orc anc c = true := by
  induction ns with
  | nil => simp [contentNodes]
  | cons n ns ih => simp [contentNodes, ih]

/-- One element child, by the steps b.i to b.iv. -/
theorem contentElement_step (orc : JsText) (anc : List Anc) (e : Element) :
    contentElement orc anc e = true ↔ ¬RegularOrDynamic anc e ∨
      (¬TagHas e "popover" ∧ ((Elem.tag ⟨e, anc⟩ = "img" ∧ TagHas e "alt") ∨
        Elem.tag ⟨e, anc⟩ = "selectedcontent" ∨
        ∃ c ∈ e.children, contentNode orc (childAnc e anc) c = true)) := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  rw [← regularOrDynamic_iff, ← tagHas_iff, ← tagHas_iff, ← contentNodes_iff]
  have hs : contentElement orc anc ⟨form, name, nsp, attrs, children, ending, sp⟩ =
      if (isRegular anc ⟨form, name, nsp, attrs, children, ending, sp⟩ ||
          form == .special .element) = true then
        if itemsHave attrs "popover" = true then false
        else if (Elem.tag ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ == "img" &&
          itemsHave attrs "alt") = true then true
        else if (Elem.tag ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ ==
          "selectedcontent") = true then true
        else contentNodes orc (Anc.element form name (attrNames attrs) :: anc) children
      else true := by rw [contentElement]; rfl
  rw [hs]
  generalize Elem.tag ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc⟩ = tag
  simp only [childAnc]
  cases (isRegular anc ⟨form, name, nsp, attrs, children, ending, sp⟩ ||
    form == .special .element)
  · simp
  · cases itemsHave attrs "popover"
    · cases itemsHave attrs "alt" <;>
        cases contentNodes orc (Anc.element form name (attrNames attrs) :: anc) children <;>
        by_cases h1 : tag = "img" <;> by_cases h2 : tag = "selectedcontent" <;> simp [h1, h2]
    · simp

theorem size_child {e : Element} {c : Node} (h : c ∈ e.children) :
    sizeOf c < sizeOf (Node.element e) := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  have := List.sizeOf_lt_of_mem h
  simp only [Node.element.sizeOf_spec, Element.mk.sizeOf_spec]
  simp only at this
  omega

/-- The function of the model decides `Counts`. -/
theorem contentNode_iff (orc : JsText) : ∀ (k : Nat) (anc : List Anc) (c : Node), sizeOf c < k →
    (contentNode orc anc c = true ↔ Counts orc anc c) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro anc c hk
    cases c with
    | text t =>
      rw [contentNode]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, String.isEmpty_iff]
      constructor
      · exact .text
      · intro h
        cases h with
        | text h => exact h
        | other h _ => exact absurd rfl (h t)
    | element e =>
      rw [contentNode, contentElement_step]
      have hin : (∃ c ∈ e.children, contentNode orc (childAnc e anc) c = true) ↔
          ∃ c ∈ e.children, Counts orc (childAnc e anc) c := by
        refine exists_congr fun c => and_congr_right fun hc => ih _ _ ?_
        have := size_child hc
        omega
      rw [hin]
      constructor
      · intro h
        by_cases hr : RegularOrDynamic anc e
        · rcases h with h | ⟨hp, ⟨h1, h2⟩ | h1 | ⟨c, hc, h1⟩⟩
          · exact absurd hr h
          · exact .img hr hp h1 h2
          · exact .selectedcontent hr hp h1
          · exact .inside hr hp hc h1
        · exact .other (by simp) (by rintro _ ⟨⟩; exact hr)
      · intro h
        cases h with
        | other _ h => exact .inl (h e rfl)
        | img _ hp h1 h2 => exact .inr ⟨hp, .inl ⟨h1, h2⟩⟩
        | selectedcontent _ hp h1 => exact .inr ⟨hp, .inr (.inl h1)⟩
        | inside _ hp hc h1 => exact .inr ⟨hp, .inr (.inr ⟨_, hc, h1⟩)⟩
    | _ => simp only [contentNode, true_iff]; exact .other (by simp) (by simp)

/-- The function of the model decides HasAccessibleContent (sec-a11y-hascontent). -/
theorem hasContent_iff (orc : JsText) (E : Elem) : hasContent orc E = true ↔ HasContent orc E := by
  unfold hasContent HasContent
  rw [contentNodes_iff]
  exact exists_congr fun c => and_congr_right fun _ => contentNode_iff orc _ _ c (Nat.lt_succ_self _)

theorem hasContent_false_iff (orc : JsText) (E : Elem) :
    hasContent orc E = false ↔ ¬HasContent orc E := by
  rw [← hasContent_iff]; simp

/-- The answer of the oracle for `s` is `String.prototype.trim` (ECMA-262 TrimString): `s` without
    a prefix and a suffix of white space and line terminators, which neither starts nor ends with
    one. -/
def TrimsAsEs (orc : JsText) (s : String) : Prop :=
  ∃ pre post, s.toList = pre ++ (orc.trim s).toList ++ post ∧
    (∀ c ∈ pre, isEsSpace c = true) ∧ (∀ c ∈ post, isEsSpace c = true) ∧
    (∀ c, (orc.trim s).toList.head? = some c → isEsSpace c = false) ∧
    (∀ c, (orc.trim s).toList.getLast? = some c → isEsSpace c = false)

/-- sec-a11y-hascontent, last sentence and step a: a text child counts as content exactly when it
    has a code point that is not ECMAScript white space. -/
theorem text_counts (orc : JsText) (anc : List Anc) (t : Text) (h : TrimsAsEs orc t.data) :
    Counts orc anc (.text t) ↔ ∃ c ∈ t.data.toList, isEsSpace c = false := by
  obtain ⟨pre, post, he, h1, h2, h3, _⟩ := h
  have hc : Counts orc anc (.text t) ↔ orc.trim t.data ≠ "" := by
    constructor
    · intro h
      cases h with
      | text h => exact h
      | other h _ => exact absurd rfl (h t)
    · exact .text
  rw [hc, he]
  constructor
  · intro hn
    cases hl : (orc.trim t.data).toList with
    | nil => exact absurd (String.toList_inj.mp (by simpa using hl)) hn
    | cons c cs => exact ⟨c, by simp, h3 c (by rw [hl]; rfl)⟩
  · rintro ⟨c, hc, hw⟩ hn
    rw [hn] at hc
    simp only [String.toList_empty, List.append_nil, List.mem_append] at hc
    rcases hc with hc | hc
    · rw [h1 c hc] at hw; cases hw
    · rw [h2 c hc] at hw; cases hw

/-- sec-a11y-hascontent, last sentence: a child that is neither a text node nor an element counts as
    content, even if it renders nothing. -/
theorem other_counts (orc : JsText) (anc : List Anc) (c : Node) (h1 : ∀ t, c ≠ .text t)
    (h2 : ∀ e, c ≠ .element e) : Counts orc anc c :=
  .other h1 (fun e h => absurd h (h2 e))

/-! ## HasLabelableDescendant (sec-a11y-haslabelable) -/

/-- `n` is a child node of `p` in the template: in the content of an element of any form, or in a
    fragment of a block or snippet. -/
inductive ChildOf (n : Node) : Node → Prop where
  | element {e : Element} : n ∈ e.children → ChildOf n (.element e)
  | branch {b : IfBlock} {br : IfBranch} : br ∈ b.branches → n ∈ br.body → ChildOf n (.ifBlock b)
  | else_ {b : IfBlock} {ns : List Node} : b.alternate = some ns → n ∈ ns → ChildOf n (.ifBlock b)
  | each {b : EachBlock} : n ∈ b.body → ChildOf n (.eachBlock b)
  | eachElse {b : EachBlock} {ns : List Node} : b.fallback = some ns → n ∈ ns →
      ChildOf n (.eachBlock b)
  | pending {b : AwaitBlock} {ns : List Node} : b.pending = some ns → n ∈ ns →
      ChildOf n (.awaitBlock b)
  | then_ {b : AwaitBlock} {cl : AwaitClause} : b.thenClause = some cl → n ∈ cl.body →
      ChildOf n (.awaitBlock b)
  | catch_ {b : AwaitBlock} {cl : AwaitClause} : b.catchClause = some cl → n ∈ cl.body →
      ChildOf n (.awaitBlock b)
  | key {b : KeyBlock} : n ∈ b.body → ChildOf n (.keyBlock b)
  | snippet {b : SnippetBlock} : n ∈ b.body → ChildOf n (.snippetBlock b)

/-- `n` is a descendant of `p`, at any depth. -/
inductive Descendant (n : Node) : Node → Prop where
  | child {p : Node} : ChildOf n p → Descendant n p
  | deeper {m p : Node} : ChildOf m p → Descendant n m → Descendant n p

/-- The labelable descendants (sec-a11y-haslabelable, with the labelable elements of
    sec-a11y-element-sets written out): a `svelte:element`, a component written as a component tag,
    a regular element of the syntax named `slot` (a legacy `slot` element or a regular one) or with
    the tag name of a labelable element, and a render tag. -/
def Labelable (n : Node) : Prop :=
  (∃ e, n = .element e ∧ (e.form = .special .element ∨ e.form = .component ∨
    (e.form = .regular ∧ e.name ∈ ["slot", "button", "input", "keygen", "meter", "output",
      "progress", "select", "textarea"]))) ∨ ∃ t, n = .renderTag t

/-- HasLabelableDescendant(E) (sec-a11y-haslabelable). -/
def HasLabelable (E : Elem) : Prop := ∃ n, Descendant n (.element E.e) ∧ Labelable n

theorem labelableNode_iff (n : Node) : labelableNode n = true ↔ Labelable n := by
  unfold Labelable
  cases n with
  | element e =>
    simp only [labelableNode, Bool.or_eq_true, Bool.and_eq_true, special_beq, component_beq,
      regular_beq, beq_iff_eq, List.contains_iff_mem, labelableElements, Node.element.injEq,
      exists_eq_left', reduceCtorEq, exists_false, or_false, List.mem_cons, List.not_mem_nil,
      or_assoc]
  | _ => simp [labelableNode]

theorem anyDesc_iff (p : Node → Bool) (ns : List Node) :
    anyDesc p ns = true ↔ ∃ m ∈ ns, p m = true ∨ anyIn p m = true := by
  induction ns with
  | nil => simp [anyDesc]
  | cons n ns ih => simp [anyDesc, ih]

theorem anyInOpt_iff (p : Node → Bool) (o : Option (List Node)) :
    anyInOpt p o = true ↔ ∃ ns, o = some ns ∧ ∃ m ∈ ns, p m = true ∨ anyIn p m = true := by
  cases o <;> simp [anyInOpt, anyDesc_iff]

theorem anyInClause_iff (p : Node → Bool) (o : Option AwaitClause) :
    anyInClause p o = true ↔ ∃ cl, o = some cl ∧ ∃ m ∈ cl.body, p m = true ∨ anyIn p m = true := by
  cases o with
  | none => simp [anyInClause]
  | some cl => obtain ⟨_, body, _, _⟩ := cl; simp [anyInClause, anyDesc_iff]

theorem anyInBranches_iff (p : Node → Bool) (bs : List IfBranch) :
    anyInBranches p bs = true ↔ ∃ br ∈ bs, ∃ m ∈ br.body, p m = true ∨ anyIn p m = true := by
  induction bs with
  | nil => simp [anyInBranches]
  | cons b bs ih =>
    obtain ⟨_, body, _⟩ := b
    simp only [anyInBranches, anyInBranch, Bool.or_eq_true, ih, anyDesc_iff, List.mem_cons,
      exists_eq_or_imp]

/-- One step of the search of the model: a child that satisfies `p`, or a descendant of one. -/
theorem anyIn_step (p : Node → Bool) (n : Node) :
    anyIn p n = true ↔ ∃ m, ChildOf m n ∧ (p m = true ∨ anyIn p m = true) := by
  cases n with
  | element e =>
    obtain ⟨_, _, _, _, children, _, _⟩ := e
    rw [anyIn, anyInElement, anyDesc_iff]
    exact ⟨fun ⟨m, h, h'⟩ => ⟨m, .element h, h'⟩, fun ⟨m, h, h'⟩ => by cases h with | element h => exact ⟨m, h, h'⟩⟩
  | ifBlock b =>
    obtain ⟨branches, alternate, sp⟩ := b
    rw [anyIn, anyInIf, Bool.or_eq_true, anyInBranches_iff, anyInOpt_iff]
    constructor
    · rintro (⟨br, hb, m, h, h'⟩ | ⟨ns, hb, m, h, h'⟩)
      · exact ⟨m, .branch hb h, h'⟩
      · exact ⟨m, .else_ hb h, h'⟩
    · rintro ⟨m, h, h'⟩
      cases h with
      | branch hb h => exact .inl ⟨_, hb, m, h, h'⟩
      | else_ hb h => exact .inr ⟨_, hb, m, h, h'⟩
  | eachBlock b =>
    obtain ⟨_, _, _, _, body, fallback, _⟩ := b
    rw [anyIn, anyInEach, Bool.or_eq_true, anyDesc_iff, anyInOpt_iff]
    constructor
    · rintro (⟨m, h, h'⟩ | ⟨ns, hb, m, h, h'⟩)
      · exact ⟨m, .each h, h'⟩
      · exact ⟨m, .eachElse hb h, h'⟩
    · rintro ⟨m, h, h'⟩
      cases h with
      | each h => exact .inl ⟨m, h, h'⟩
      | eachElse hb h => exact .inr ⟨_, hb, m, h, h'⟩
  | awaitBlock b =>
    obtain ⟨_, pending, th, ca, _⟩ := b
    rw [anyIn, anyInAwait, Bool.or_eq_true, Bool.or_eq_true, anyInOpt_iff, anyInClause_iff,
      anyInClause_iff]
    constructor
    · rintro ((⟨ns, hb, m, h, h'⟩ | ⟨ns, hb, m, h, h'⟩) | ⟨ns, hb, m, h, h'⟩)
      · exact ⟨m, .pending hb h, h'⟩
      · exact ⟨m, .then_ hb h, h'⟩
      · exact ⟨m, .catch_ hb h, h'⟩
    · rintro ⟨m, h, h'⟩
      cases h with
      | pending hb h => exact .inl (.inl ⟨_, hb, m, h, h'⟩)
      | then_ hb h => exact .inl (.inr ⟨_, hb, m, h, h'⟩)
      | catch_ hb h => exact .inr ⟨_, hb, m, h, h'⟩
  | keyBlock b =>
    obtain ⟨_, body, _⟩ := b
    rw [anyIn, anyInKey, anyDesc_iff]
    exact ⟨fun ⟨m, h, h'⟩ => ⟨m, .key h, h'⟩, fun ⟨m, h, h'⟩ => by cases h with | key h => exact ⟨m, h, h'⟩⟩
  | snippetBlock b =>
    obtain ⟨_, _, _, body, _⟩ := b
    rw [anyIn, anyInSnippet, anyDesc_iff]
    exact ⟨fun ⟨m, h, h'⟩ => ⟨m, .snippet h, h'⟩, fun ⟨m, h, h'⟩ => by cases h with | snippet h => exact ⟨m, h, h'⟩⟩
  | _ =>
    simp only [anyIn, Bool.false_eq_true, false_iff]
    rintro ⟨m, h, _⟩
    cases h

/-- A child node is smaller than its parent. -/
theorem childOf_size {m n : Node} (h : ChildOf m n) : sizeOf m < sizeOf n := by
  cases h with
  | element h => exact size_child h
  | @branch b br hb h =>
    obtain ⟨branches, alternate, sp⟩ := b
    obtain ⟨test, body, sp'⟩ := br
    have h1 := List.sizeOf_lt_of_mem hb
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.ifBlock.sizeOf_spec, IfBlock.mk.sizeOf_spec, IfBranch.mk.sizeOf_spec] at *
    omega
  | @else_ b ns hb h =>
    obtain ⟨branches, alternate, sp⟩ := b
    cases hb
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.ifBlock.sizeOf_spec, IfBlock.mk.sizeOf_spec, Option.some.sizeOf_spec] at *
    omega
  | @each b h =>
    obtain ⟨_, _, _, _, body, fallback, _⟩ := b
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.eachBlock.sizeOf_spec, EachBlock.mk.sizeOf_spec] at *
    omega
  | @eachElse b ns hb h =>
    obtain ⟨_, _, _, _, body, fallback, _⟩ := b
    cases hb
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.eachBlock.sizeOf_spec, EachBlock.mk.sizeOf_spec, Option.some.sizeOf_spec] at *
    omega
  | @pending b ns hb h =>
    obtain ⟨_, pending, th, ca, _⟩ := b
    cases hb
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.awaitBlock.sizeOf_spec, AwaitBlock.mk.sizeOf_spec, Option.some.sizeOf_spec] at *
    omega
  | @then_ b cl hb h =>
    obtain ⟨_, pending, th, ca, _⟩ := b
    obtain ⟨_, body, _, _⟩ := cl
    cases hb
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.awaitBlock.sizeOf_spec, AwaitBlock.mk.sizeOf_spec, Option.some.sizeOf_spec,
      AwaitClause.mk.sizeOf_spec] at *
    omega
  | @catch_ b cl hb h =>
    obtain ⟨_, pending, th, ca, _⟩ := b
    obtain ⟨_, body, _, _⟩ := cl
    cases hb
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.awaitBlock.sizeOf_spec, AwaitBlock.mk.sizeOf_spec, Option.some.sizeOf_spec,
      AwaitClause.mk.sizeOf_spec] at *
    omega
  | @key b h =>
    obtain ⟨_, body, _⟩ := b
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.keyBlock.sizeOf_spec, KeyBlock.mk.sizeOf_spec] at *
    omega
  | @snippet b h =>
    obtain ⟨_, _, _, body, _⟩ := b
    have h2 := List.sizeOf_lt_of_mem h
    simp only [Node.snippetBlock.sizeOf_spec, SnippetBlock.mk.sizeOf_spec] at *
    omega

/-- The search of the model finds exactly the descendants (sec-a11y-haslabelable). -/
theorem anyIn_iff (p : Node → Bool) (n : Node) :
    anyIn p n = true ↔ ∃ m, Descendant m n ∧ p m = true := by
  constructor
  · suffices h : ∀ k n, sizeOf n < k → anyIn p n = true → ∃ m, Descendant m n ∧ p m = true from
      h _ n (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro n hk h
      obtain ⟨m, hm, h | h⟩ := (anyIn_step p n).mp h
      · exact ⟨m, .child hm, h⟩
      · have := childOf_size hm
        obtain ⟨m', hd, hp⟩ := ih m (by omega) h
        exact ⟨m', .deeper hm hd, hp⟩
  · rintro ⟨m, hd, hp⟩
    induction hd with
    | child h => exact (anyIn_step p _).mpr ⟨m, h, .inl hp⟩
    | deeper h _ ih => exact (anyIn_step p _).mpr ⟨_, h, .inr ih⟩

/-- The function of the model decides HasLabelableDescendant (sec-a11y-haslabelable). -/
theorem hasLabelable_iff (E : Elem) : hasLabelableDescendant E = true ↔ HasLabelable E := by
  have : hasLabelableDescendant E = anyIn labelableNode (.element E.e) := by
    obtain ⟨⟨_, _, _, _, _, _, _⟩, _⟩ := E
    rw [anyIn, anyInElement]; rfl
  rw [this, anyIn_iff]
  simp only [labelableNode_iff, HasLabelable]

theorem hasLabelable_false_iff (E : Elem) :
    hasLabelableDescendant E = false ↔ ¬HasLabelable E := by
  rw [← hasLabelable_iff]; simp

/-- sec-a11y-haslabelable, last sentence: a special element other than `svelte:element`
    (`svelte:self`, `svelte:component`, `svelte:fragment`, ...) is not a labelable descendant, but
    its descendants are searched: an element whose only child it is has a labelable descendant
    exactly when the special element has one. -/
theorem special_transparent (E : Elem) (e : Element) (k : SpecialKind) (hf : e.form = .special k)
    (hk : k ≠ .element) (hc : E.e.children = [.element e]) (anc : List Anc) :
    HasLabelable E ↔ HasLabelable ⟨e, anc⟩ := by
  have hnot : ¬Labelable (.element e) := by
    rintro (⟨e', h, h'⟩ | ⟨t, h⟩)
    · cases h
      rw [hf] at h'
      simp [hk] at h'
    · cases h
  constructor
  · rintro ⟨n, hd, hl⟩
    cases hd with
    | child h =>
      cases h with
      | element h =>
        rw [hc, List.mem_singleton] at h
        subst h; exact absurd hl hnot
    | deeper h hd =>
      cases h with
      | element h =>
        rw [hc, List.mem_singleton] at h
        subst h; exact ⟨n, hd, hl⟩
  · rintro ⟨n, hd, hl⟩
    exact ⟨n, .deeper (.element (by rw [hc]; simp)) hd, hl⟩

/-- HasLabelableDescendant by the child nodes of `E`. -/
theorem hasLabelable_children (E : Elem) : HasLabelable E ↔
    ∃ m ∈ E.e.children, Labelable m ∨ ∃ n, Descendant n m ∧ Labelable n := by
  constructor
  · rintro ⟨n, hd, hl⟩
    cases hd with
    | child h => cases h with | element h => exact ⟨n, h, .inl hl⟩
    | deeper h hd => cases h with | element h => exact ⟨_, h, .inr ⟨n, hd, hl⟩⟩
  · rintro ⟨m, hm, hl | ⟨n, hd, hl⟩⟩
    · exact ⟨m, .child (.element hm), hl⟩
    · exact ⟨n, .deeper (.element hm) hd, hl⟩

/-- sec-a11y-haslabelable, last sentence, for a special element among any other children: writing
    its content in its place changes nothing. -/
theorem special_flatten (E E' : Elem) (e : Element) (k : SpecialKind) (hf : e.form = .special k)
    (hk : k ≠ .element) (pre post : List Node) (h : E.e.children = pre ++ .element e :: post)
    (h' : E'.e.children = pre ++ e.children ++ post) : HasLabelable E ↔ HasLabelable E' := by
  have hs := (special_transparent ⟨{ e with children := [.element e] }, []⟩ e k hf hk rfl [])
  have hnot : ¬Labelable (.element e) := by
    rintro (⟨e', h, h'⟩ | ⟨t, h⟩)
    · cases h
      rw [hf] at h'
      simp [hk] at h'
    · cases h
  rw [hasLabelable_children, hasLabelable_children] at hs
  simp only [List.mem_singleton, exists_eq_left, hnot, false_or] at hs
  rw [hasLabelable_children, hasLabelable_children, h, h']
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, hnot,
    false_or] at hs ⊢
  rw [hs, or_assoc]

/-! ## IsValidAutocomplete (sec-a11y-isvalidautocomplete) -/

/-- `t` starts with `section-`. -/
def SectionToken (t : String) : Prop := ∃ rest, t = "section-" ++ rest

/-- `l` is empty or one token for which `P` holds. -/
def Optional (P : String → Prop) (l : List String) : Prop := l = [] ∨ ∃ t, l = [t] ∧ P t

/-- The lists of tokens that sec-a11y-isvalidautocomplete steps 4 to 9 accept, as a grammar over
    four tables: an optional `section-` token, an optional address type token, then either an
    autofill field name token, or an optional contact type token and a contact field name token, and
    at last an optional `webauthn`. -/
def AutofillOf (address fields kinds contact : List String) (ts : List String) : Prop :=
  ∃ sect addr field last, ts = sect ++ addr ++ field ++ last ∧
    Optional SectionToken sect ∧ Optional (· ∈ address) addr ∧
    ((∃ t ∈ fields, field = [t]) ∨
      ∃ kind, Optional (· ∈ kinds) kind ∧ ∃ t ∈ contact, field = kind ++ [t]) ∧
    Optional (· = "webauthn") last

/-- `AutofillOf` with the tables of sec-a11y-autofill-tokens written out here, not taken from the
    model: a token that the model lacks, or has in the wrong table, makes `validTokens_iff` false. -/
def Autofill : List String → Prop :=
  AutofillOf ["shipping", "billing"]
    ["", "on", "off", "name", "honorific-prefix", "given-name", "additional-name", "family-name",
      "honorific-suffix", "nickname", "username", "new-password", "current-password",
      "one-time-code", "organization-title", "organization", "street-address", "address-line1",
      "address-line2", "address-line3", "address-level4", "address-level3", "address-level2",
      "address-level1", "country", "country-name", "postal-code", "cc-name", "cc-given-name",
      "cc-additional-name", "cc-family-name", "cc-number", "cc-exp", "cc-exp-month", "cc-exp-year",
      "cc-csc", "cc-type", "transaction-currency", "transaction-amount", "language", "bday",
      "bday-day", "bday-month", "bday-year", "sex", "url", "photo"]
    ["home", "work", "mobile", "fax", "pager"]
    ["tel", "tel-country-code", "tel-national", "tel-area-code", "tel-local", "tel-local-prefix",
      "tel-local-suffix", "tel-extension", "email", "impp"]

/-- Removing the first token if it satisfies `p`, as the steps of the clause do. -/
def dropFirst (p : String → Bool) (ts : List String) : List String :=
  match ts with
  | t :: r => if p t then r else ts
  | [] => []

/-- Steps 4 to 9 of sec-a11y-isvalidautocomplete on the tokens, as the model computes them. -/
def validTokens (ts : List String) : Bool :=
  let ts := dropFirst addressTypeTokens.contains (dropFirst (·.startsWith "section-") ts)
  let rest : Option (List String) :=
    if ts.head?.any autofillFieldNameTokens.contains then some ts.tail
    else
      let ts := dropFirst contactTypeTokens.contains ts
      if ts.head?.any contactFieldNameTokens.contains then some ts.tail else none
  match rest with
  | none => false
  | some ts => (dropFirst (· == "webauthn") ts).isEmpty

theorem isValidAutocomplete_str (orc : JsText) (v : String) :
    isValidAutocomplete orc (.str v) = true ↔
      v = "" ∨ validTokens (orc.splitWs (orc.toLowerCase (orc.trim v))) = true := by
  have h : isValidAutocomplete orc (.str v) = if v.isEmpty then true else
      validTokens (orc.splitWs (orc.toLowerCase (orc.trim v))) := rfl
  rw [h]
  by_cases hv : v = ""
  · subst hv; simp
  · have : v.isEmpty = false := by rw [← Bool.not_eq_true, String.isEmpty_iff]; exact hv
    simp only [this, Bool.false_eq_true, ite_false, hv, false_or]

theorem section_iff (t : String) : t.startsWith "section-" = true ↔ SectionToken t := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨String.ofList r, String.toList_inj.mp (by simp [← hr])⟩
  · rintro ⟨rest, rfl⟩
    exact ⟨rest.toList, by simp⟩

/-- No token of the tables starts with `section-`, and `webauthn` is in none of them, so the steps
    remove what the grammar reads there. -/
theorem tables_section : ∀ t ∈ addressTypeTokens ++ autofillFieldNameTokens ++ contactTypeTokens ++
    contactFieldNameTokens, t.startsWith "section-" = false ∧ t ≠ "webauthn" := by
  have : ∀ t ∈ addressTypeTokens ++ autofillFieldNameTokens ++ contactTypeTokens ++
      contactFieldNameTokens, "section-".toList.isPrefixOf t.toList = false ∧ t ≠ "webauthn" := by
    decide +kernel
  intro t ht
  refine ⟨?_, (this t ht).2⟩
  rw [← Bool.not_eq_true, String.startsWith_string_iff, ← List.isPrefixOf_iff_prefix, (this t ht).1]
  simp

theorem dropFirst_split (p : String → Bool) (ts : List String) :
    ∃ l, Optional (fun t => p t = true) l ∧ ts = l ++ dropFirst p ts := by
  cases ts with
  | nil => exact ⟨[], .inl rfl, rfl⟩
  | cons t r =>
    cases h : p t
    · exact ⟨[], .inl rfl, by simp [dropFirst, h]⟩
    · exact ⟨[t], .inr ⟨t, rfl, h⟩, by simp [dropFirst, h]⟩

/-- Removing an optional token gives the rest when the rest does not start with such a token. -/
theorem dropFirst_optional (p : String → Bool) (l r : List String)
    (hl : Optional (fun t => p t = true) l) (hr : ∀ t ∈ r.head?, p t = false) :
    dropFirst p (l ++ r) = r := by
  rcases hl with rfl | ⟨t, rfl, ht⟩
  · cases r with
    | nil => rfl
    | cons t r => simp [dropFirst, hr t (by simp)]
  · simp [dropFirst, ht]

theorem head_any (p : String → Bool) (ts : List String) (h : ts.head?.any p = true) :
    ∃ t, p t = true ∧ ts = t :: ts.tail := by
  cases ts with
  | nil => simp at h
  | cons t r => exact ⟨t, by simpa using h, rfl⟩

/-- The steps 4 to 9 accept exactly the lists of the grammar over the tables of the model: since the
    tables are disjoint (`autofillTokens_disjoint`, `tables_section`), removing tokens from the front
    never takes one that a later part of the grammar needs. -/
theorem validTokens_model (ts : List String) : validTokens ts = true ↔ AutofillOf addressTypeTokens
    autofillFieldNameTokens contactTypeTokens contactFieldNameTokens ts := by
  obtain ⟨d1, d2, d3⟩ := autofillTokens_disjoint
  have ds := tables_section
  simp only [List.mem_append] at ds
  constructor
  · intro h
    obtain ⟨sect, hs, e1⟩ := dropFirst_split (·.startsWith "section-") ts
    obtain ⟨addr, ha, e2⟩ := dropFirst_split addressTypeTokens.contains
      (dropFirst (·.startsWith "section-") ts)
    simp only [section_iff] at hs
    simp only [List.contains_iff_mem] at ha
    unfold validTokens at h
    dsimp only at h
    generalize dropFirst addressTypeTokens.contains (dropFirst (·.startsWith "section-") ts) = u at *
    have finish : ∀ field r, u = field ++ r → (dropFirst (· == "webauthn") r).isEmpty = true →
        ((∃ t ∈ autofillFieldNameTokens, field = [t]) ∨
          ∃ kind, Optional (· ∈ contactTypeTokens) kind ∧
            ∃ t ∈ contactFieldNameTokens, field = kind ++ [t]) → AutofillOf addressTypeTokens
          autofillFieldNameTokens contactTypeTokens contactFieldNameTokens ts := by
      intro field r hu hw hf
      obtain ⟨last, hl, e3⟩ := dropFirst_split (· == "webauthn") r
      rw [List.isEmpty_iff.mp hw, List.append_nil] at e3
      simp only [beq_iff_eq] at hl
      exact ⟨sect, addr, field, last, by rw [e1, e2, hu, e3]; simp, hs, ha, hf, hl⟩
    by_cases h1 : u.head?.any autofillFieldNameTokens.contains = true
    · simp only [h1, ite_true] at h
      obtain ⟨t, ht, hu⟩ := head_any _ _ h1
      exact finish [t] u.tail hu h (.inl ⟨t, List.contains_iff_mem.mp ht, rfl⟩)
    · simp only [h1, Bool.false_eq_true, ite_false] at h
      obtain ⟨kind, hk, e4⟩ := dropFirst_split contactTypeTokens.contains u
      simp only [List.contains_iff_mem] at hk
      generalize dropFirst contactTypeTokens.contains u = w at *
      by_cases h2 : w.head?.any contactFieldNameTokens.contains = true
      · simp only [h2, ite_true] at h
        obtain ⟨t, ht, hw⟩ := head_any _ _ h2
        exact finish (kind ++ [t]) w.tail (by rw [e4]; conv => lhs; rw [hw]
                                              simp) h
          (.inr ⟨kind, hk, t, List.contains_iff_mem.mp ht, rfl⟩)
      · simp [h2] at h
  · rintro ⟨sect, addr, field, last, rfl, hs, ha, hf, hl⟩
    have hlast : (dropFirst (· == "webauthn") last).isEmpty = true := by
      rcases hl with rfl | ⟨t, rfl, rfl⟩ <;> rfl
    -- the first token of `field ++ last`
    have hhead : ∀ t ∈ (field ++ last).head?, t ∈ autofillFieldNameTokens ∨
        t ∈ contactTypeTokens ∨ t ∈ contactFieldNameTokens := by
      rcases hf with ⟨t, ht, rfl⟩ | ⟨kind, rfl | ⟨k, rfl, hk⟩, t, ht, rfl⟩
      · intro x hx; simp at hx; subst hx; exact .inl ht
      · intro x hx; simp at hx; subst hx; exact .inr (.inr ht)
      · intro x hx; simp at hx; subst hx; exact .inr (.inl hk)
    have e1 : dropFirst (·.startsWith "section-") (sect ++ addr ++ field ++ last) =
        addr ++ (field ++ last) := by
      rw [List.append_assoc, List.append_assoc]
      refine dropFirst_optional _ _ _ (by simpa only [section_iff] using hs) ?_
      rcases ha with rfl | ⟨a, rfl, ha⟩
      · intro t ht
        exact (ds t (by rcases hhead t ht with h | h | h <;> simp [h])).1
      · intro t ht; simp at ht; subst ht; exact (ds a (by simp [ha])).1
    have e2 : dropFirst addressTypeTokens.contains (addr ++ (field ++ last)) = field ++ last := by
      refine dropFirst_optional _ _ _ (by simpa only [List.contains_iff_mem] using ha) ?_
      intro t ht
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      intro hm
      rcases hhead t ht with h | h | h
      · exact (d1 t hm).1 h
      · exact (d1 t hm).2.1 h
      · exact (d1 t hm).2.2 h
    unfold validTokens
    dsimp only
    rw [e1, e2]
    rcases hf with ⟨t, ht, rfl⟩ | ⟨kind, hk, t, ht, rfl⟩
    · have : autofillFieldNameTokens.contains t = true := List.contains_iff_mem.mpr ht
      simp only [List.cons_append, List.nil_append, List.head?_cons, Option.any_some, this, ite_true,
        List.tail_cons, hlast]
    · have e3 : dropFirst contactTypeTokens.contains (kind ++ [t] ++ last) = t :: last := by
        rw [List.append_assoc]
        refine dropFirst_optional _ _ _ (by simpa only [List.contains_iff_mem] using hk) ?_
        intro x hx; simp at hx; subst hx
        rw [← Bool.not_eq_true, List.contains_iff_mem]
        exact fun h => d3 t h ht
      have e4 : (kind ++ [t] ++ last).head?.any autofillFieldNameTokens.contains = false := by
        rcases hk with rfl | ⟨k, rfl, hk⟩
        · simp only [List.nil_append, List.cons_append, List.head?_cons, Option.any_some]
          rw [← Bool.not_eq_true, List.contains_iff_mem]
          exact fun h => (d2 t h).2 ht
        · simp only [List.cons_append, List.head?_cons, Option.any_some]
          rw [← Bool.not_eq_true, List.contains_iff_mem]
          exact fun h => (d2 k h).1 hk
      have : contactFieldNameTokens.contains t = true := List.contains_iff_mem.mpr ht
      simp only [e3, e4, Bool.false_eq_true, ite_false, List.head?_cons, Option.any_some, this,
        ite_true, List.tail_cons, hlast]

/-- The steps 4 to 9 accept exactly the lists of the grammar `Autofill`, whose tables are those of
    the clause. -/
theorem validTokens_iff (ts : List String) : validTokens ts = true ↔ Autofill ts :=
  validTokens_model ts

/-- The tokens of a value (sec-a11y-isvalidautocomplete step 3), with the ECMAScript operations of
    the oracle. -/
def valueTokens (orc : JsText) (v : String) : List String :=
  orc.splitWs (orc.toLowerCase (orc.trim v))

/-! ## The conditions of the requirements (sec-a11y-element-specific-checks) -/

/-- *labelled*: the element has an attribute named `aria-label`, `aria-labelledby` or `title`. -/
def Labelled (E : Elem) : Prop := ∃ n ∈ ["aria-label", "aria-labelledby", "title"], HasAttr E n

/-- StaticValue of the attribute named `n` is null: the attribute is absent, or has a value that is
    not one static text. -/
def ValueNull (E : Elem) (n : String) : Prop :=
  ∀ a, E.attr n = some a → ¬NoValue a ∧ ∀ s, ¬StaticText a s

/-- a11y.consider-explicit-label. -/
def NeedsLabel (orc : JsText) (E : Elem) : Prop :=
  (E.tag = "a" ∨ E.tag = "button") ∧ ¬HasSpread E ∧ ¬Labelled E ∧ ¬HasContent orc E ∧
    ¬ValueIs E "aria-hidden" "true" ∧ ValueNull E "inert"

/-- The element has a `bind:textContent`, `bind:innerHTML` or `bind:innerText` directive
    (sec-a11y-attribute-model). -/
def EditableBinding (E : Elem) : Prop :=
  ∃ d, AttrItem.directive d ∈ E.e.attributes ∧ d.kind = .bind ∧
    d.name ∈ ["textContent", "innerHTML", "innerText"]

/-- a11y.missing-content. -/
def MissingContent (orc : JsText) (E : Elem) : Prop :=
  E.tag ∈ ["h1", "h2", "h3", "h4", "h5", "h6"] ∧ ¬HasSpread E ∧ ¬Labelled E ∧
    ¬EditableBinding E ∧ ¬HasContent orc E

/-- a11y.label-control. -/
def LabelWithoutControl (E : Elem) : Prop :=
  E.tag = "label" ∧ ¬HasSpread E ∧ ¬HasAttr E "for" ∧ ¬HasLabelable E

/-- a11y.autocomplete: the attribute named `autocomplete` has no value, or a static text that is not
    empty and whose tokens are not in the grammar. A dynamic value is never reported. -/
def BadAutocomplete (orc : JsText) (E : Elem) : Prop :=
  E.tag = "input" ∧ HasAttr E "type" ∧ ∃ a, E.attr "autocomplete" = some a ∧
    (NoValue a ∨ ∃ v, StaticText a v ∧ v ≠ "" ∧ ¬Autofill (valueTokens orc v))

/-- A regular element with the tag name `n`, as a node (not `slot` or `title`, so its ancestors do
    not matter). -/
def ElementNamed (n : String) (c : Node) : Prop :=
  ∃ e, c = .element e ∧ e.form = .regular ∧ e.name = n

/-- `tr` is the first child node of the element that is a regular element with tag name `track`:
    a direct child, before which there is no other one. -/
def FirstTrack (E : Elem) (tr : Element) : Prop :=
  ∃ pre post, E.e.children = pre ++ .element tr :: post ∧ ElementNamed "track" (.element tr) ∧
    ∀ c ∈ pre, ¬ElementNamed "track" c

/-- a11y.media-caption: the first `track`, if there is one, has neither a spread nor an attribute
    named `kind` with the static value `captions`. -/
def MissingCaption (E : Elem) : Prop :=
  E.tag = "video" ∧ ¬HasSpread E ∧ ¬HasAttr E "muted" ∧ ¬ValueIs E "aria-hidden" "true" ∧
    HasAttr E "src" ∧ ∀ tr, FirstTrack E tr →
      ¬HasSpread ⟨tr, childAnc E.e E.anc⟩ ∧ ¬ValueIs ⟨tr, childAnc E.e E.anc⟩ "kind" "captions"

/-- A child node of a `figure` that is an entry of *children* (a11y.figcaption-index): not a
    comment, and not a text node of only U+0020, U+0009, U+000D and U+000A. -/
def Entry (c : Node) : Prop :=
  (∀ m, c ≠ .comment m) ∧
    ∀ t, c = .text t → ∃ x ∈ t.data.toList, x.toNat ∉ [0x20, 0x09, 0x0D, 0x0A]

/-- a11y.figcaption-index: the first `figcaption` child has an entry of *children* before it and one
    after it. -/
def FigcaptionInside (E : Elem) : Prop :=
  E.tag = "figure" ∧ ∃ pre f post, E.e.children = pre ++ f :: post ∧
    ElementNamed "figcaption" f ∧ (∀ c ∈ pre, ¬ElementNamed "figcaption" c) ∧
    (∃ c ∈ pre, Entry c) ∧ ∃ c ∈ post, Entry c

/-! ## The checks of the model are these conditions -/

theorem labelled_false_iff (E : Elem) : labelled E = false ↔ ¬Labelled E := by
  simp [labelled, Labelled, has_false_iff, and_assoc]

theorem valueNull_iff (E : Elem) (n : String) : E.sv n = .null ↔ ValueNull E n := by
  unfold Elem.sv ValueNull
  cases E.attr n with
  | none => simp [staticValue]
  | some a => simp only [Option.some.injEq, forall_eq', staticValue_null]

theorem editableBinding_false_iff (E : Elem) :
    E.contentEditableBinding = false ↔ ¬EditableBinding E := by
  rw [← Bool.not_eq_true, not_congr]
  simp only [Elem.contentEditableBinding, List.any_eq_true, EditableBinding]
  have hk : ∀ k : DirectiveKind, (k == .bind) = true ↔ k = .bind := by
    intro k; cases k <;> simp <;> rfl
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | directive d =>
      simp only [Bool.and_eq_true, List.contains_iff_mem, hk] at h
      exact ⟨d, hi, h⟩
    | _ => cases h
  · rintro ⟨d, hd, h⟩
    exact ⟨_, hd, by simpa only [Bool.and_eq_true, List.contains_iff_mem, hk] using h⟩

theorem considerExplicitLabel_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .considerExplicitLabel = true ↔ NeedsLabel orc E := by
  simp only [elementHolds, NeedsLabel, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    Bool.not_eq_eq_eq_not, Bool.not_true, hasSpread_false_iff, labelled_false_iff,
    hasContent_false_iff, ← sv_iff, ← valueNull_iff, ne_eq, and_assoc]

theorem missingContent_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .missingContent = true ↔ MissingContent orc E := by
  simp only [elementHolds, MissingContent, Bool.and_eq_true, List.contains_iff_mem, headingElements,
    Bool.not_eq_eq_eq_not, Bool.not_true, hasSpread_false_iff, labelled_false_iff,
    editableBinding_false_iff, hasContent_false_iff, and_assoc]

theorem labelControl_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .labelControl = true ↔ LabelWithoutControl E := by
  simp only [elementHolds, LabelWithoutControl, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, hasSpread_false_iff, has_false_iff,
    hasLabelable_false_iff, and_assoc]

theorem autocomplete_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .autocomplete = true ↔ BadAutocomplete orc E := by
  simp only [elementHolds, BadAutocomplete, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, has_iff_hasAttr, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← has_iff_hasAttr, has_iff_attr]
  unfold Elem.sv
  cases E.attr "autocomplete" with
  | none => simp
  | some a =>
    simp only [Option.some.injEq, exists_eq', true_and, exists_eq_left', ← staticValue_boolean,
      ← staticValue_str]
    cases staticValue (some a) with
    | null => simp [isValidAutocomplete]
    | true_ => simp [isValidAutocomplete]
    | str v =>
      rw [← Bool.not_eq_true, isValidAutocomplete_str, validTokens_iff]
      simp [valueTokens]

theorem elementNamed_iff (n : String) (e : Element) :
    (e.form == .regular && e.name == n) = true ↔ ElementNamed n (.element e) := by
  rw [Bool.and_eq_true, regular_beq, beq_iff_eq]
  unfold ElementNamed
  simp

theorem firstTrack_iff (E : Elem) (tr : Element) : firstTrack E.e = some tr ↔ FirstTrack E tr := by
  unfold firstTrack FirstTrack
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨pre, c, post, h, hc, hp⟩
    cases c with
    | element e =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
      obtain ⟨hc, rfl⟩ := hc
      refine ⟨pre, post, h, (elementNamed_iff _ _).mp hc, ?_⟩
      rintro x hx ⟨e', rfl, hn⟩
      have := hp _ hx
      simp only [(elementNamed_iff "track" e').mpr ⟨e', rfl, hn⟩, ite_true] at this
      cases this
    | _ => cases hc
  · rintro ⟨pre, post, h, hc, hp⟩
    refine ⟨pre, .element tr, post, h, by simp only [(elementNamed_iff _ _).mpr hc, ite_true], ?_⟩
    intro x hx
    cases x with
    | element e' =>
      have := hp _ hx
      rw [← elementNamed_iff, Bool.not_eq_true] at this
      simp only [this, Bool.false_eq_true, ite_false]
    | _ => rfl

theorem mediaCaption_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .mediaCaption = true ↔ MissingCaption E := by
  simp only [elementHolds, MissingCaption, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Bool.not_eq_eq_eq_not, Bool.not_true, hasSpread_false_iff, has_false_iff, has_iff_hasAttr,
    ← sv_iff, ne_eq, and_assoc, ← firstTrack_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  cases firstTrack E.e with
  | none => simp
  | some tr =>
    simp only [Bool.or_eq_false_iff, hasSpread_false_iff, beq_eq_false_iff_ne, ne_eq,
      Option.some.injEq, forall_eq']

theorem isFigcaption_iff (c : Node) : isFigcaption c = true ↔ ElementNamed "figcaption" c := by
  cases c with
  | element e => exact elementNamed_iff _ _
  | _ => simp [isFigcaption, ElementNamed]

/-- The filter of the model keeps the entries of *children*. -/
theorem mem_figureChildren (e : Element) (c : Node) :
    c ∈ figureChildren e ↔ c ∈ e.children ∧ Entry c := by
  have hs : ∀ x : Char, (x == ' ' || x == '\t' || x == '\r' || x == '\n') = true ↔
      x.toNat ∈ [0x20, 0x09, 0x0D, 0x0A] := by
    intro x
    have h : ∀ d : Char, x = d ↔ x.toNat = d.toNat := fun d => Char.toNat_inj.symm
    simp only [Bool.or_eq_true, beq_iff_eq, h, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    exact Iff.rfl
  unfold figureChildren
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  unfold Entry
  cases c with
  | text t =>
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, List.all_eq_true, hs]
    simp
  | _ => simp

theorem figure_split (p : Node → Bool) (l : List Node) :
    (match l.findIdx? p with
      | some i => i != 0 && i + 1 != l.length
      | none => false) = true ↔
    ∃ pre f post, l = pre ++ f :: post ∧ p f = true ∧ (∀ c ∈ pre, p c = false) ∧
      pre ≠ [] ∧ post ≠ [] := by
  cases h : l.findIdx? p with
  | none =>
    rw [List.findIdx?_eq_none_iff] at h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨pre, f, post, rfl, hf, _⟩
    rw [h f (by simp)] at hf; cases hf
  | some i =>
    obtain ⟨hi, hp, hb⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨l.take i, l[i], l.drop (i + 1), by simp, hp, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        rw [List.length_take] at hj
        rw [List.getElem_take]
        simpa using hb j (by omega)
      · intro h'
        have := congrArg List.length h'
        simp only [List.length_take, List.length_nil] at this
        omega
      · intro h'
        have := congrArg List.length h'
        simp only [List.length_drop, List.length_nil] at this
        omega
    · rintro ⟨pre, f, post, rfl, hf, hpre, h1, h2⟩
      have hl : i = pre.length := by
        rcases Nat.lt_trichotomy i pre.length with hlt | heq | hgt
        · rw [List.getElem_append_left hlt] at hp
          rw [hpre _ (List.getElem_mem hlt)] at hp; cases hp
        · exact heq
        · have := hb pre.length hgt
          simp [hf] at this
      subst hl
      have := List.length_pos_iff.mpr h1
      have := List.length_pos_iff.mpr h2
      simp only [List.length_append, List.length_cons]
      omega

theorem figcaptionIndex_holds (orc : JsText) (E : Elem) :
    elementHolds orc E .figcaptionIndex = true ↔ FigcaptionInside E := by
  simp only [elementHolds, FigcaptionInside, Bool.and_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ?_
  refine (show _ ↔ _ from figure_split isFigcaption (figureChildren E.e)).trans ?_
  have hE : ∀ f, isFigcaption f = true → Entry f := by
    intro f hf
    obtain ⟨e, rfl, _⟩ := (isFigcaption_iff f).mp hf
    exact ⟨by simp, by simp⟩
  have hm := mem_figureChildren E.e
  constructor
  · rintro ⟨pre, f, post, h, hf, hpre, h1, h2⟩
    obtain ⟨l1, l2, hl, e1, e2⟩ := List.filter_eq_append_iff.mp h
    obtain ⟨m1, m2, hl2, e3, _, e4⟩ := List.filter_eq_cons_iff.mp e2
    refine ⟨l1 ++ m1, f, m2, by rw [hl, hl2]; simp, (isFigcaption_iff f).mp hf, ?_, ?_, ?_⟩
    · intro c hc hc'
      have hc' := (isFigcaption_iff c).mpr hc'
      have hk := ((hm c).mpr ⟨by rw [hl, hl2]; simp only [List.mem_append, List.mem_cons] at *
                                 rcases hc with h | h <;> simp [h], hE c hc'⟩)
      have hk := (List.mem_filter.mp hk).2
      rcases List.mem_append.mp hc with hc | hc
      · have := hpre c (by rw [← e1]; exact List.mem_filter.mpr ⟨hc, hk⟩)
        rw [this] at hc'; cases hc'
      · exact e3 c hc hk
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h1
      have : c ∈ figureChildren E.e := by rw [h]; simp [hc]
      rw [← e1] at hc
      exact ⟨c, List.mem_append_left _ (List.mem_filter.mp hc).1, ((hm c).mp this).2⟩
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h2
      have : c ∈ figureChildren E.e := by rw [h]; simp [hc]
      rw [← e4] at hc
      exact ⟨c, (List.mem_filter.mp hc).1, ((hm c).mp this).2⟩
  · rintro ⟨pre, f, post, h, hf, hpre, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
    have hf' := (isFigcaption_iff f).mpr hf
    obtain ⟨q, hq⟩ : ∃ q, figureChildren E.e = E.e.children.filter q := ⟨_, rfl⟩
    have keep : ∀ c ∈ E.e.children, Entry c → q c = true := fun c h1 h2 =>
      (List.mem_filter.mp (hq ▸ (hm c).mpr ⟨h1, h2⟩)).2
    have hkf := keep f (by rw [h]; simp) (hE f hf')
    have hka := keep a (by rw [h]; simp [ha]) ha'
    have hkb := keep b (by rw [h]; simp [hb]) hb'
    refine ⟨pre.filter q, f, post.filter q, ?_, hf', ?_,
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨ha, hka⟩),
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hb, hkb⟩)⟩
    · rw [hq, h, List.filter_append, List.filter_cons_of_pos hkf]
    · intro c hc
      rw [← Bool.not_eq_true, isFigcaption_iff]
      exact hpre c (List.mem_filter.mp hc).1

/-! ## The requirements -/

/-- **a11y.consider-explicit-label**: `a11y_consider_explicit_label` is emitted once for each
    element whose tag name is `a` or `button`, that has no spread and no attribute named
    `aria-label`, `aria-labelledby` or `title`, no child of which counts as content
    (`HasContent`), whose attribute named `aria-hidden` does not have the static text `true`, and
    whose attribute named `inert`, if any, is dynamic; and never otherwise. -/
theorem consider_explicit_label : OncePerElement .a11y_consider_explicit_label NeedsLabel :=
  oncePerElement_rule .considerExplicitLabel _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) considerExplicitLabel_holds

/-- **a11y.missing-content**: `a11y_missing_content` is emitted once for each element whose tag name
    is `h1` to `h6`, that has no spread, no attribute named `aria-label`, `aria-labelledby` or
    `title`, no content-editable binding, and no child that counts as content; and never otherwise.
    The condition mentions no attribute named `contenteditable`. -/
theorem missing_content : OncePerElement .a11y_missing_content MissingContent :=
  oncePerElement_rule .missingContent _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) missingContent_holds

/-- **a11y.label-control**: `a11y_label_has_associated_control` is emitted once for each element
    whose tag name is `label`, that has no spread, no attribute named `for` and no labelable
    descendant at any depth (`HasLabelable`); and never otherwise. -/
theorem label_control :
    OncePerElement .a11y_label_has_associated_control fun _ E => LabelWithoutControl E :=
  oncePerElement_rule .labelControl _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) labelControl_holds

/-- **a11y.autocomplete**: `a11y_autocomplete_valid` is emitted once for each element whose tag name
    is `input`, that has an attribute named `type`, and whose attribute named `autocomplete` has no
    value, or a static text that is not empty and whose tokens are not in the grammar `Autofill`;
    and never otherwise. The condition mentions no spread. -/
theorem autocomplete : OncePerElement .a11y_autocomplete_valid BadAutocomplete :=
  oncePerElement_rule .autocomplete _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) autocomplete_holds

/-- **a11y.media-caption**: `a11y_media_has_caption` is emitted once for each element whose tag name
    is `video`, that has no spread, no attribute named `muted`, no `aria-hidden` with the static
    text `true`, and an attribute named `src`, unless its first `track` child (`FirstTrack`) has a
    spread or `kind` with the static text `captions`; and never otherwise. -/
theorem media_caption : OncePerElement .a11y_media_has_caption fun _ E => MissingCaption E :=
  oncePerElement_rule .mediaCaption _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) mediaCaption_holds

/-- **a11y.figcaption-index**: `a11y_figcaption_index` is emitted once for each element whose tag
    name is `figure` and whose first `figcaption` child has, among the child nodes before it and
    among those after it, one that is neither a comment nor white space text; and never otherwise. -/
theorem figcaption_index : OncePerElement .a11y_figcaption_index fun _ E => FigcaptionInside E :=
  oncePerElement_rule .figcaptionIndex _ (by decide)
    (by intro r; cases r <;> simp [Rule.code]) figcaptionIndex_holds

/-! ## The remarks of the requirements -/

/-- a11y.consider-explicit-label, the parenthesis: "an `inert` attribute with a static value or no
    value suppresses the warning; a dynamic one does not". An attribute with a dynamic value has a
    null StaticValue, and one without a value or with a static text, `inert="false"` included, has
    not. -/
theorem inert_forms (orc : JsText) (E : Elem) (a : Attribute) (h : E.attr "inert" = some a) :
    (NoValue a → ¬NeedsLabel orc E) ∧ (∀ s, StaticText a s → ¬NeedsLabel orc E) ∧
      (Dynamic a → ValueNull E "inert") := by
  refine ⟨fun hn hl => (hl.2.2.2.2.2 a h).1 hn, fun s hs hl => (hl.2.2.2.2.2 a h).2 s hs, ?_⟩
  intro hd
  rw [← valueNull_iff]
  unfold Elem.sv
  rw [h, staticValue_dynamic a hd]

/-- a11y.autocomplete, last sentence: "This rule applies even when *E* has a spread". A spread
    anywhere in the start tag does not change whether the rule is reported. -/
theorem autocomplete_spread (orc : JsText) (E E' : Elem) (pre post : List AttrItem) (x : Js)
    (sp : Span) (hf : E'.e.form = E.e.form) (hn : E'.e.name = E.e.name)
    (h : E.e.attributes = pre ++ post) (h' : E'.e.attributes = pre ++ .spread x sp :: post) :
    BadAutocomplete orc E' ↔ BadAutocomplete orc E := by
  have hp : E'.plain = E.plain := by simp [Elem.plain, h, h']
  have ht : E'.tag = E.tag := by unfold Elem.tag Elem.dynamic; rw [hf, hn]
  unfold BadAutocomplete Elem.attr
  simp only [← has_iff_hasAttr, Elem.has, hp, ht]

/-- HasAccessibleContent looks at the ancestors only to classify `slot` and `title` elements. -/
theorem counts_congr (orc : JsText) {anc : List Anc} {c : Node} (h : Counts orc anc c) :
    ∀ anc', Ctx.enclosing anc' = Ctx.enclosing anc → Counts orc anc' c := by
  have hr : ∀ {anc anc' : List Anc} {e : Element}, Ctx.enclosing anc' = Ctx.enclosing anc →
      (RegularOrDynamic anc' e ↔ RegularOrDynamic anc e) := by
    intro anc anc' e h
    unfold RegularOrDynamic RegularAnc
    rw [h]
  induction h with
  | text h => intro _ _; exact .text h
  | other h1 h2 => intro _ h; exact .other h1 fun e he => (not_congr (hr h)).mpr (h2 e he)
  | img h1 h2 h3 h4 => intro _ h; exact .img ((hr h).mpr h1) h2 h3 h4
  | selectedcontent h1 h2 h3 => intro _ h; exact .selectedcontent ((hr h).mpr h1) h2 h3
  | inside h1 h2 h3 _ ih =>
    intro _ h
    exact .inside ((hr h).mpr h1) h2 h3 (ih _ (by simp only [childAnc, Ctx.enclosing, h]))

/-- a11y.missing-content, last sentence: "A `contenteditable` attribute alone does not suppress the
    warning". An attribute of that name, with any value and anywhere in the start tag, does not
    change whether the rule is reported. -/
theorem contenteditable_irrelevant (orc : JsText) (E E' : Elem) (pre post : List AttrItem)
    (a : Attribute) (ha : a.name = "contenteditable") (hc : E'.e.children = E.e.children)
    (hf : E'.e.form = E.e.form) (hn : E'.e.name = E.e.name) (hanc : E'.anc = E.anc)
    (h : E.e.attributes = pre ++ post) (h' : E'.e.attributes = pre ++ .attribute a :: post) :
    MissingContent orc E' ↔ MissingContent orc E := by
  have ht : E'.tag = E.tag := by unfold Elem.tag Elem.dynamic; rw [hf, hn]
  have hs : HasSpread E' ↔ HasSpread E := by simp [HasSpread, h, h', or_and_right, exists_or]
  have hb : EditableBinding E' ↔ EditableBinding E := by simp [EditableBinding, h, h']
  have hl : Labelled E' ↔ Labelled E := by
    have : ∀ n, n ≠ "contenteditable" → (HasAttr E' n ↔ HasAttr E n) := by
      intro n hne
      unfold HasAttr IsPlain
      refine exists_congr fun b => and_congr_left fun hb => and_congr_left fun _ => ?_
      have : b ≠ a := by rintro rfl; exact hne (hb.symm.trans ha)
      simp [h, h', this]
    unfold Labelled
    simp [this]
  have he : Ctx.enclosing (childAnc E'.e E'.anc) = Ctx.enclosing (childAnc E.e E.anc) := by
    have : (attrNames E'.e.attributes).contains "shadowrootmode" =
        (attrNames E.e.attributes).contains "shadowrootmode" := by
      rw [h, h']; simp [attrNames, ha]
    simp only [childAnc, Ctx.enclosing, hf, hn, hanc, this]
  have hh : HasContent orc E' ↔ HasContent orc E := by
    unfold HasContent
    rw [hc]
    exact exists_congr fun c => and_congr_right fun _ =>
      ⟨fun h => counts_congr orc h _ he.symm, fun h => counts_congr orc h _ he⟩
  unfold MissingContent
  rw [ht, hs, hb, hl, hh]

/-- a11y.attr.dynamic for this rule: a dynamic `autocomplete` is never reported. -/
theorem autocomplete_dynamic (orc : JsText) (E : Elem) (a : Attribute)
    (h : E.attr "autocomplete" = some a) (hd : Dynamic a) : ¬BadAutocomplete orc E := by
  rintro ⟨_, _, b, hb, h'⟩
  rw [h] at hb; cases hb
  have := (staticValue_null a).mp (staticValue_dynamic a hd)
  rcases h' with h' | ⟨v, h', _⟩
  · exact this.1 h'
  · exact this.2 v h'

/-- a11y.autocomplete with the white space of ECMAScript spelled out: when the oracle trims and
    splits as ECMA-262, the value is `pre ++ mid ++ post` with white space around `mid`, and the
    tokens are the pieces of the lowercased `mid` between its maximal runs of white space. -/
theorem tokens_es (orc : JsText) (v : String) (h1 : TrimsAsEs orc v)
    (h2 : SplitsAsEs orc (orc.toLowerCase (orc.trim v))) :
    ∃ pre mid post, v.toList = pre ++ mid.toList ++ post ∧
      (∀ c ∈ pre ++ post, isEsSpace c = true) ∧
      (∀ c, mid.toList.head? = some c ∨ mid.toList.getLast? = some c → isEsSpace c = false) ∧
      SplitAt isEsSpace (orc.toLowerCase mid).toList ((valueTokens orc v).map String.toList) := by
  obtain ⟨pre, post, he, a, b, c, d⟩ := h1
  refine ⟨pre, orc.trim v, post, he, ?_, ?_, (splitRuns_iff _ _ _).mp h2.symm⟩
  · intro x hx; exact (List.mem_append.mp hx).elim (a x) (b x)
  · intro x hx; exact hx.elim (c x) (d x)

/-- The first `track` child is unique. -/
theorem firstTrack_unique {E : Elem} {t t' : Element} (h : FirstTrack E t) (h' : FirstTrack E t') :
    t = t' := by
  rw [← firstTrack_iff] at h h'
  exact Option.some.inj (h.symm.trans h')

/-- a11y.media-caption, last sentence: "Later `track` elements are not considered". With a first
    `track` child `tr`, the warning depends on what follows it in no way. -/
theorem media_later (orc : JsText) (e : Element) (anc : List Anc) (pre post post' : List Node)
    (tr : Element) (ht : ElementNamed "track" (.element tr))
    (hp : ∀ c ∈ pre, ¬ElementNamed "track" c) :
    elementHolds orc ⟨{ e with children := pre ++ .element tr :: post }, anc⟩ .mediaCaption =
      elementHolds orc ⟨{ e with children := pre ++ .element tr :: post' }, anc⟩ .mediaCaption := by
  have h : ∀ q, firstTrack { e with children := pre ++ .element tr :: q } = some tr := fun q =>
    (firstTrack_iff ⟨{ e with children := pre ++ .element tr :: q }, anc⟩ tr).mpr
      ⟨pre, q, rfl, ht, hp⟩
  simp only [elementHolds, h]
  rfl

end SvelteStatic.Pkg92AnnexCDiagnostics04
