/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: the errors and warnings of single elements and
  attributes (sec-element-classification, sec-self-closing-tags, sec-raw-text-elements,
  sec-attributes-early-errors, sec-attributes-warnings).

  `checkMarkup` is `checkAll` with one correction. The rules about regular elements of
  `XCtx.elementDiags` and `Ctx.elementDiags` also look at legacy slot elements and at title elements,
  which are not regular elements (sec-classifyelement), and the rule for quoted values also looks at the
  `this` attribute of `svelte:component`, which is its component expression (sec-legacy-svelte-component).
  `XCtx.markupDiags` runs the same two functions without these cases.

  This module says in words of the requirements when each code is reported for one element
  (`Finding`), and proves that the rules report exactly that (`mem_markupDiags`).
  `Pkg02Markup07Reqs.lean` lifts it to components.
-/
import SvelteStatic.Pkg02Markup06Scripts
import SvelteStatic.Pkg02Markup07Clean
import SvelteStatic.Pkg15Components02
import SvelteStatic.Pkg16SpecialElements02

namespace SvelteStatic

open SvelteCore

namespace Pkg02Markup07

/-- The codes of the base rules that the package is about (attr.unquoted-sequence,
    attr.sequence-expression, attr.warning.avoid-is, markup.textarea.value-conflict). -/
def baseCode : Code → Bool
  | .attribute_unquoted_sequence | .attribute_invalid_sequence_expression
  | .attribute_avoid_is | .textarea_invalid_content => true
  | _ => false

/-- The codes of the package, except `attribute_duplicate`, which `checkAll` reports for all start tags
    (sec-attributes-early-errors, sec-attributes-warnings, sec-element-classification). -/
def markupCode : AnyCode → Bool
  | .base c => baseCode c
  | .ext .attribute_invalid_name | .ext .attribute_illegal_colon | .ext .attribute_invalid_property_name
  | .ext .attribute_quoted | .ext .element_invalid_self_closing_tag | .ext .component_name_lowercase
  | .ext .svelte_meta_invalid_tag => true
  | _ => false

/-- An element without its `this` attribute, if it is a `svelte:element` or `svelte:component`: the
    attribute is the tag or component expression (sec-svelte-element-static-semantics,
    sec-legacy-svelte-component). -/
def dropThis (e : Element) : Element :=
  { e with attributes := e.attributes.filter fun
      | .attribute a => !(Ctx.thisAttribute? e).any (fun t => decide (t.span = a.span))
      | _ => true }

end Pkg02Markup07

open Pkg02Markup07

/-- The errors and warnings of the package for one element: none for a legacy slot element or a title
    element, which are not regular elements (sec-classifyelement), and otherwise those of the rules of
    `checkAll` (sec-attributes-early-errors, sec-attributes-warnings, sec-self-closing-tags,
    sec-element-classification). -/
def XCtx.markupDiags (y : XCtx) (v : FragVisit) (ign : List String) (e : Element) : List XDiagnostic :=
  if Ctx.isSlotElement v.ancestors e || Ctx.isTitleElement v.ancestors e then [] else
    (y.elementDiags v ign e).filter (fun d => d.code != .ext .attribute_quoted) ++
      (y.elementDiags v ign (dropThis e)).filter (fun d => d.code == .ext .attribute_quoted) ++
      ((y.x.elementDiags v ign e).filter fun d => baseCode d.code).map XDiagnostic.ofBase

/-- Whether a diagnostic is reported: a component of a custom renderer is exempt from some codes
    (`rendererExempt`), and a comment of a script (markup.ignore.script) or the `warningFilter` option
    (options.compile.warning-filter) can suppress a warning. -/
def XCtx.reports (y : XCtx) (filtered : List String) (d : XDiagnostic) : Bool :=
  !(y.isCustomRenderer && XCtx.rendererExempt d.code) &&
    !(d.severity == .warning && ((y.x.scriptIgnoreCodes d.span).contains d.code.name || filtered.contains d.code.name))

/-- The errors and warnings of the package for every element of the template (sec-elements,
    sec-attributes). -/
def XCtx.checkMarkupElements (y : XCtx) (filtered : List String) : List XDiagnostic :=
  (y.x.visits.flatMap fun v => v.nodes.zipIdx.flatMap fun (n, i) =>
    match n with
    | .element e => y.markupDiags v (y.x.nodeIgnores v i) e
    | _ => []).filter (y.reports filtered)

namespace Pkg02Markup07

/-- **The diagnostics of a component**: those of `checkAll`, with the codes of the package reported by
    `checkMarkupElements` (sec-diagnostic-codes). -/
def checkMarkup (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) : List XDiagnostic :=
  (checkAll syn st jc co filtered c).filter (fun d => !markupCode d.code) ++
    (Pkg02Markup06.checked syn st jc co c).checkMarkupElements filtered

open SvelteStatic.XCtx SvelteStatic.Pkg15Components02
open SvelteStatic.Pkg02Markup06 (ancOf)
open SvelteStatic.Pkg16SpecialElements02 (Regular)

/-! ## The words of the requirements -/

/-- **An invalid attribute name** (attr.name.invalid): it starts with an ASCII digit, `-` or `.`, or it
    contains one of the listed characters. -/
def InvalidName (n : String) : Prop :=
  (∃ c r, n.toList = c :: r ∧ c ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.']) ∨
  ∃ c ∈ n.toList, c ∈ ['^', '$', '@', '%', '&', '#', '?', '!', '|', '(', ')', '[', ']', '{', '}', '*', '+', '~', ';']

/-- **A name with an illegal colon** (attr.warning.illegal-colon): it contains `:` and does not start with
    `xmlns:`, `xlink:` or `xml:`. -/
def IllegalColon (n : String) : Prop :=
  ':' ∈ n.toList ∧ ∀ p ∈ ["xmlns:", "xlink:", "xml:"], ¬ ∃ r, n = p ++ r

/-- **A quoted attribute value that consists of a single expression chunk** (attr.warning.quoted). -/
def QuotedExpression (v : AttrValue) : Prop :=
  ∃ q ex sp, v = .chunks q [.expression ex sp] ∧ q ≠ .unquoted

/-- **A custom element** (attr.warning.quoted): a regular element whose name contains `-` or that has an
    `is` attribute. -/
def CustomTag (e : Element) : Prop :=
  e.form = .regular ∧ ('-' ∈ e.name.toList ∨ ∃ a, .attribute a ∈ e.attributes ∧ a.name = "is")

/-- A character of `[a-zA-Z-]` (markup.warning.self-closing). -/
def PrefixChar (c : Char) : Prop := ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨ c = '-'

/-- `r` is `n` "with every prefix matching `[a-zA-Z-]*:` removed" (markup.warning.self-closing): `n` is a
    sequence of such prefixes and `r`, and `r` has no such prefix. -/
def Unprefixed (n r : String) : Prop :=
  (∃ ps : List (List Char), (∀ p ∈ ps, ∀ c ∈ p, PrefixChar c) ∧
    n.toList = ps.flatMap (· ++ [':']) ++ r.toList) ∧
  ¬ ∃ p t, (∀ c ∈ p, PrefixChar c) ∧ r.toList = p ++ ':' :: t

/-- **An element that must not be self-closing** (markup.warning.self-closing): its tag name without the
    prefixes is not a void element name, an SVG element name or a MathML element name. -/
def NotSelfClosable (n : String) : Prop :=
  ∃ r, Unprefixed n r ∧ isVoidName r = false ∧ r ∉ svgElementNames ∧ r ∉ mathmlElementNames

/-- **The name of an import that is never referenced** (markup.warning.component-name-lowercase): in
    the scope `env`, the name is that of an import binding of the instance script or of the module
    script, and no reference of the component (`refs`) refers to this binding. -/
def UnusedImport (refs : List RefOcc) (env : Env) (n : String) : Prop :=
  ∃ b, resolve env n = some b ∧ b.form = .import_ ∧ (b.scope = .instance ∨ b.scope = .module) ∧
    ∀ r ∈ refs, ∀ b', r.binding = some b' → ¬ (b.name = b'.name ∧ b.span = b'.span)

/-- **A regular element or `svelte:element`** with the constructs `anc` around it, as ClassifyElement
    defines them (sec-classifyelement): not a legacy slot element and not a title element. -/
def Host (anc : List Anc) (e : Element) : Prop :=
  Regular (ancOf (.element e)) anc ∨ e.form = .special .element

/-- What the requirements of the package say about one element, with the constructs `anc` around it, in
    the scope `env`: the code, and where it is reported, for each of them. The last argument tells
    whether an HTML comment can ignore the code: it is a warning (markup.ignore.suppress). -/
inductive Finding (y : XCtx) (anc : List Anc) (env : Env) (e : Element) : AnyCode → Span → Prop
  /-- attr.name.invalid -/
  | name {a} : Host anc e → .attribute a ∈ e.attributes → InvalidName a.name →
      Finding y anc env e (.ext .attribute_invalid_name) a.span
  /-- attr.warning.illegal-colon -/
  | colon {a} : Host anc e ∨ ComponentLike e → .attribute a ∈ e.attributes → IllegalColon a.name →
      Finding y anc env e (.ext .attribute_illegal_colon) a.span
  /-- attr.warning.property-name -/
  | property {a} : Host anc e → .attribute a ∈ e.attributes → a.name = "className" ∨ a.name = "htmlFor" →
      Finding y anc env e (.ext .attribute_invalid_property_name) a.span
  /-- attr.warning.quoted -/
  | quoted {a} : y.x.runes = true → ComponentLike e ∨ CustomTag e ∧ Regular (ancOf (.element e)) anc →
      .attribute a ∈ e.attributes → ¬ IsThis e a → QuotedExpression a.value →
      Finding y anc env e (.ext .attribute_quoted) a.span
  /-- markup.warning.self-closing -/
  | selfClosing : Regular (ancOf (.element e)) anc → e.ending = .selfClosing → NotSelfClosable e.name →
      Finding y anc env e (.ext .element_invalid_self_closing_tag) e.span
  /-- markup.warning.component-name-lowercase -/
  | lowercase : Regular (ancOf (.element e)) anc → UnusedImport y.x.refs env e.name →
      Finding y anc env e (.ext .component_name_lowercase) e.span
  /-- markup.classify.special -/
  | unknown : e.form = .special .unknown → Finding y anc env e (.ext .svelte_meta_invalid_tag) e.span
  /-- attr.unquoted-sequence -/
  | unquoted {a} : y.x.runes = true → Host anc e ∨ ComponentLike e → .attribute a ∈ e.attributes →
      ¬ IsThis e a → UnquotedChunks a.value → Finding y anc env e (.base .attribute_unquoted_sequence) a.span
  /-- attr.sequence-expression, component.attr.sequence-expression -/
  | sequence {a} : y.x.runes = true → Host anc e ∨ ComponentLike e → .attribute a ∈ e.attributes →
      ¬ IsThis e a → SequenceValue y.x.syn a.value →
      Finding y anc env e (.base .attribute_invalid_sequence_expression) a.span
  /-- component.attr.sequence-expression.attach -/
  | attach {ex sp} : ComponentLike e → .attach ex sp ∈ e.attributes → Unparenthesized y.x.syn ex →
      Finding y anc env e (.base .attribute_invalid_sequence_expression) sp
  /-- attr.warning.avoid-is -/
  | avoidIs {a} : Host anc e → .attribute a ∈ e.attributes → a.name = "is" →
      Finding y anc env e (.base .attribute_avoid_is) a.span
  /-- markup.textarea.value-conflict -/
  | textarea : Regular (ancOf (.element e)) anc → e.name = "textarea" → e.children ≠ [] →
      (∃ a, .attribute a ∈ e.attributes ∧ a.name = "value") →
      Finding y anc env e (.base .textarea_invalid_content) e.span

/-! ## The tests of the model decide them -/

theorem isDigit_mem (c : Char) :
    (c.isDigit = true ∨ c = '-' ∨ c = '.') ↔ c ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.'] := by
  constructor
  · rintro (h | rfl | rfl)
    · simp only [Char.isDigit, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : 48 ≤ c.toNat := h.1
      have h2 : c.toNat ≤ 57 := h.2
      have : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm
      generalize c.toNat = k at *
      subst this
      have : k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · decide
    · decide
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem invalidName_iff (n : String) : invalidAttrName n = true ↔ InvalidName n := by
  unfold invalidAttrName InvalidName
  rw [Bool.or_eq_true]
  refine or_congr ?_ ?_
  · cases n.toList with
    | nil => simp
    | cons c r =>
      simp only [List.head?_cons, Option.any_some, Bool.or_eq_true, beq_iff_eq, or_assoc, isDigit_mem]
      constructor
      · intro h; exact ⟨c, r, rfl, h⟩
      · rintro ⟨_, _, h1, h2⟩; cases h1; exact h2
  · simp only [List.any_eq_true, List.contains_iff_mem]; rfl

theorem starts_iff (n p : String) : n.startsWith p = true ↔ ∃ r, n = p ++ r := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨String.ofList t, String.toList_inj.mp (by simp [← ht])⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.toList, by simp⟩

theorem illegalColon_iff (n : String) :
    (n.contains ':' && !(n.startsWith "xmlns:" || n.startsWith "xlink:" || n.startsWith "xml:")) = true ↔
      IllegalColon n := by
  unfold IllegalColon
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_false_iff]
  simp only [← Bool.not_eq_true, starts_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_assoc]
  refine and_congr_left' ?_
  simp

theorem prefixChar_iff (c : Char) : (c.isAlpha || c == '-') = true ↔ PrefixChar c := by
  unfold PrefixChar
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ((h | h) | h)
    · exact .inr (.inl ⟨h.1, h.2⟩)
    · exact .inl ⟨h.1, h.2⟩
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inl (.inr ⟨h.1, h.2⟩)
    · exact .inl (.inl ⟨h.1, h.2⟩)
    · exact .inr h

theorem colon_not_prefix : ¬ PrefixChar ':' := by unfold PrefixChar; decide

/-- The prefixes `[a-zA-Z-]*:` of a name are read in only one way (markup.warning.self-closing). -/
theorem prefix_unique {p p' t t' : List Char} (h : ∀ c ∈ p, PrefixChar c) (h' : ∀ c ∈ p', PrefixChar c)
    (he : p ++ ':' :: t = p' ++ ':' :: t') : p = p' ∧ t = t' := by
  induction p generalizing p' with
  | nil =>
    cases p' with
    | nil => exact ⟨rfl, by simpa using he⟩
    | cons c p' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      exact absurd (he.1 ▸ h' c List.mem_cons_self) colon_not_prefix
  | cons c p ih =>
    cases p' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      exact absurd (he.1 ▸ h c List.mem_cons_self) colon_not_prefix
    | cons c' p' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨rfl, rfl⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
        (fun c hc => h' c (List.mem_cons_of_mem _ hc)) he
      exact ⟨rfl, rfl⟩

/-- Removing the prefixes gives one result (markup.warning.self-closing). -/
theorem unprefixed_unique {n r r' : String} (h : Unprefixed n r) (h' : Unprefixed n r') : r = r' := by
  obtain ⟨⟨ps, h1, h2⟩, h3⟩ := h
  obtain ⟨⟨qs, h4, h5⟩, h6⟩ := h'
  rw [h2] at h5
  clear h2
  refine String.toList_inj.mp ?_
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => simpa using h5
    | cons q qs =>
      exact absurd ⟨q, qs.flatMap (· ++ [':']) ++ r'.toList, h4 q List.mem_cons_self, by simpa using h5⟩ h3
  | cons p ps ih =>
    cases qs with
    | nil =>
      exact absurd ⟨p, ps.flatMap (· ++ [':']) ++ r.toList, h1 p List.mem_cons_self, by simpa using h5.symm⟩ h6
    | cons q qs =>
      have := prefix_unique (h1 p List.mem_cons_self) (h4 q List.mem_cons_self)
        (t := ps.flatMap (· ++ [':']) ++ r.toList) (t' := qs.flatMap (· ++ [':']) ++ r'.toList) (by simpa using h5)
      exact ih (fun p hp => h1 p (List.mem_cons_of_mem _ hp)) qs (fun p hp => h4 p (List.mem_cons_of_mem _ hp)) this.2

theorem take_prefix : ∀ cs : List Char,
    (∀ c ∈ cs.takeWhile (fun ch => ch.isAlpha || ch == '-'), PrefixChar c) ∧
    cs.takeWhile (fun ch => ch.isAlpha || ch == '-') ++
      cs.drop (cs.takeWhile (fun ch => ch.isAlpha || ch == '-')).length = cs ∧
    ∀ c r, cs.drop (cs.takeWhile (fun ch => ch.isAlpha || ch == '-')).length = c :: r → ¬ PrefixChar c := by
  intro cs
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i h
      refine ⟨?_, by simp [ih.2.1], by simpa using ih.2.2⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (prefixChar_iff _).mp h
      · exact ih.1 c hc
    · rename_i h
      refine ⟨by simp, by simp, ?_⟩
      intro c r hc
      simp only [List.length_nil, List.drop_zero, List.cons.injEq] at hc
      rw [← hc.1]; exact fun hp => h ((prefixChar_iff _).mpr hp)

theorem strip_go : ∀ (k : Nat) (cs : List Char), cs.length < k →
    (∃ ps : List (List Char), (∀ p ∈ ps, ∀ c ∈ p, PrefixChar c) ∧
      cs = ps.flatMap (· ++ [':']) ++ stripPrefixes.go k cs) ∧
    ¬ ∃ p t, (∀ c ∈ p, PrefixChar c) ∧ stripPrefixes.go k cs = p ++ ':' :: t := by
  intro k
  induction k with
  | zero => intro cs h; omega
  | succ k ih =>
    intro cs hk
    obtain ⟨h1, h2, h3⟩ := take_prefix cs
    unfold stripPrefixes.go
    dsimp only
    generalize hp : cs.takeWhile (fun ch => ch.isAlpha || ch == '-') = p at h1 h2 h3 ⊢
    split
    · rename_i h
      have h : (cs.drop p.length).head? = some ':' := by simpa using h
      obtain ⟨t, ht⟩ : ∃ t, cs.drop p.length = ':' :: t := by
        cases hd : cs.drop p.length with
        | nil => rw [hd] at h; cases h
        | cons c t => rw [hd] at h; cases h; exact ⟨t, rfl⟩
      have h4 : cs.drop (p.length + 1) = t := by
        rw [← List.drop_drop, ht]; rfl
      have hlen : t.length < k := by
        rw [← h4, List.length_drop]
        have : cs ≠ [] := by rintro rfl; simp at ht
        have := List.length_pos_iff.mpr this
        omega
      rw [h4]
      obtain ⟨⟨ps, h5, h6⟩, h7⟩ := ih t hlen
      refine ⟨⟨p :: ps, ?_, ?_⟩, h7⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h1
        · exact h5 q hq
      · rw [List.flatMap_cons, List.append_assoc, ← h6, List.append_assoc, List.singleton_append, ← ht, h2]
    · rename_i h
      refine ⟨⟨[], by simp, by simp⟩, ?_⟩
      rintro ⟨q, t, h4, h5⟩
      apply h
      have : ∀ (p q : List Char) (d t : List Char), (∀ c ∈ p, PrefixChar c) → (∀ c ∈ q, PrefixChar c) →
          (∀ c r, d = c :: r → ¬ PrefixChar c) → p ++ d = q ++ ':' :: t → d.head? = some ':' := by
        intro p
        induction p with
        | nil =>
          intro q d t _ hq hd he
          cases q with
          | nil => simp only [List.nil_append] at he; rw [he]; rfl
          | cons c q => exact absurd (hq c List.mem_cons_self) (hd c _ he)
        | cons c p ihp =>
          intro q d t hp hq hd he
          cases q with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
            exact absurd (he.1 ▸ hp c List.mem_cons_self) colon_not_prefix
          | cons c' q =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact ihp q d t (fun c hc => hp c (List.mem_cons_of_mem _ hc))
              (fun c hc => hq c (List.mem_cons_of_mem _ hc)) hd he.2
      rw [this p q _ t h1 h4 h3 (h2.trans h5)]; rfl

/-- `stripPrefixes` removes the prefixes (markup.warning.self-closing). -/
theorem stripPrefixes_unprefixed (n : String) : Unprefixed n (stripPrefixes n) := by
  have := strip_go (n.length + 1) n.toList (by rw [String.length_toList]; omega)
  unfold Unprefixed stripPrefixes
  rw [String.toList_ofList]
  exact this

theorem notSelfClosable_iff (n : String) :
    (isVoidName (stripPrefixes n) || svgElementNames.contains (stripPrefixes n) ||
      mathmlElementNames.contains (stripPrefixes n)) = false ↔ NotSelfClosable n := by
  have hm : ∀ l : List String, l.contains (stripPrefixes n) = false ↔ stripPrefixes n ∉ l := by
    intro l; rw [← Bool.not_eq_true, List.contains_iff_mem]
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, hm, hm, and_assoc]
  constructor
  · exact fun h => ⟨_, stripPrefixes_unprefixed n, h⟩
  · rintro ⟨r, hr, h⟩
    rw [unprefixed_unique (stripPrefixes_unprefixed n) hr]; exact h

theorem mem_plainAttrs {e : Element} {a : Attribute} : a ∈ plainAttrs e ↔ .attribute a ∈ e.attributes := mem_attrs

theorem customTag_iff (e : Element) : isCustomElementTag e = true ↔ CustomTag e := by
  unfold isCustomElementTag CustomTag
  rw [Bool.and_eq_true, form_beq, Bool.or_eq_true]
  refine and_congr_right fun _ => or_congr (by simp) ?_
  simp only [List.any_eq_true, mem_plainAttrs, beq_iff_eq]

theorem quote_beq (a b : Quote) : (a != b) = true ↔ a ≠ b := by cases a <;> cases b <;> decide

/-! ## Regular elements -/

theorem regular_iff (anc : List Anc) (e : Element) : Regular (ancOf (.element e)) anc ↔
    e.form = .regular ∧ (Ctx.isSlotElement anc e || Ctx.isTitleElement anc e) = false := by
  unfold Regular ancOf Ctx.isSlotElement Ctx.isTitleElement
  simp only [Anc.element.injEq]
  constructor
  · rintro ⟨_, _, ⟨hf, rfl, rfl⟩, h1, h2⟩
    refine ⟨hf, ?_⟩
    rw [(form_beq _ _).mpr hf]
    revert h1 h2
    by_cases hs : e.name = "slot" <;> by_cases ht : e.name = "title" <;>
      cases (Ctx.enclosing anc).1 <;> cases (Ctx.enclosing anc).2 <;>
      simp_all
  · rintro ⟨hf, h⟩
    refine ⟨_, _, ⟨hf, rfl, rfl⟩, ?_⟩
    rw [(form_beq _ _).mpr hf] at h
    revert h
    by_cases hs : e.name = "slot" <;> by_cases ht : e.name = "title" <;>
      cases (Ctx.enclosing anc).1 <;> cases (Ctx.enclosing anc).2 <;>
      simp_all

/-- An element that is not regular by its form is neither a slot element nor a title element
    (sec-classifyelement). -/
theorem exempt_form {anc : List Anc} {e : Element} (h : e.form ≠ .regular) :
    (Ctx.isSlotElement anc e || Ctx.isTitleElement anc e) = false := by
  have : (e.form == .regular) = false := by rw [← Bool.not_eq_true, form_beq]; exact h
  unfold Ctx.isSlotElement Ctx.isTitleElement
  simp [this]

theorem host_iff (anc : List Anc) (e : Element) : Host anc e ↔
    RegularLike e ∧ (Ctx.isSlotElement anc e || Ctx.isTitleElement anc e) = false := by
  unfold Host RegularLike
  rw [regular_iff]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨.inl h1, h2⟩
    · exact ⟨.inr h, exempt_form (by rw [h]; exact fun h => by cases h)⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr h1

/-! ## The attributes without `this` -/

theorem mem_dropThis {e : Element} {a : Attribute} :
    .attribute a ∈ (dropThis e).attributes ↔ .attribute a ∈ e.attributes ∧ ¬ IsThis e a := by
  unfold dropThis
  simp only [List.mem_filter, Bool.not_eq_true', isThis_iff]

theorem dropThis_same (e : Element) : Ctx.isRegularLike (dropThis e) = Ctx.isRegularLike e ∧
    Ctx.isComponentLike (dropThis e) = Ctx.isComponentLike e := ⟨rfl, rfl⟩

/-- `this` is an attribute of a `svelte:element` or `svelte:component` only, so the custom elements are the
    same (attr.warning.quoted). -/
theorem customTag_dropThis (e : Element) : CustomTag (dropThis e) ↔ CustomTag e := by
  unfold CustomTag
  refine and_congr_right fun hf => ?_
  have : ∀ a, ¬ IsThis e a := by
    rintro a ⟨h | h, -⟩ <;> rw [show e.form = .regular from hf] at h <;> cases h
  simp only [mem_dropThis, this, not_false_eq_true, and_true]
  rfl

/-! ## The rules of `XCtx.elementDiags` -/

/-- The warning `k` at `s`, if no HTML comment ignores it (markup.ignore.suppress). -/
def Warned (ign : List String) (k : XCode) (s : Span) (d : XDiagnostic) : Prop := k.name ∉ ign ∧ d = xdiag k s

theorem mem_xwarn {ign : List String} {k : XCode} {s : Span} {d : XDiagnostic} :
    d ∈ XCtx.warn ign k s ↔ Warned ign k s d := by
  unfold XCtx.warn Warned
  split
  · rename_i h
    simp [List.contains_iff_mem.mp h]
  · rename_i h
    rw [List.contains_iff_mem] at h
    simp [h]

theorem mem_ite_nil {α : Type} {p : Prop} [Decidable p] {l : List α} {d : α} :
    d ∈ (if p then l else []) ↔ p ∧ d ∈ l := by split <;> simp_all

theorem span_beq (a b : Span) : (a == b) = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show (a1 == b1 && a2 == b2) = true ↔ _
  simp

/-- The rules of `XCtx.elementDiags`, one by one (sec-attributes-early-errors, sec-attributes-warnings,
    sec-self-closing-tags, sec-element-classification). -/
theorem mem_elementDiags (y : XCtx) (v : FragVisit) (ign : List String) (e : Element) (d : XDiagnostic) :
    d ∈ y.elementDiags v ign e ↔
      (RegularLike e ∧ ∃ a, .attribute a ∈ e.attributes ∧ InvalidName a.name ∧ d = xdiag .attribute_invalid_name a.span) ∨
      ((RegularLike e ∨ ComponentLike e) ∧ ∃ a, .attribute a ∈ e.attributes ∧ IllegalColon a.name ∧
        Warned ign .attribute_illegal_colon a.span d) ∨
      (RegularLike e ∧ ∃ a, .attribute a ∈ e.attributes ∧ (a.name = "className" ∨ a.name = "htmlFor") ∧
        Warned ign .attribute_invalid_property_name a.span d) ∨
      ((y.x.runes = true ∧ (ComponentLike e ∨ CustomTag e)) ∧ ∃ a, .attribute a ∈ e.attributes ∧
        QuotedExpression a.value ∧ Warned ign .attribute_quoted a.span d) ∨
      ((e.form = .regular ∧ Ctx.isSlotElement v.ancestors e = false ∧ e.ending = .selfClosing) ∧
        NotSelfClosable e.name ∧ Warned ign .element_invalid_self_closing_tag e.span d) ∨
      (e.form = .regular ∧ UnusedImport y.x.refs v.env e.name ∧ Warned ign .component_name_lowercase e.span d) ∨
      (e.form = .special .unknown ∧ d = xdiag .svelte_meta_invalid_tag e.span) := by
  unfold XCtx.elementDiags
  dsimp only
  simp only [List.mem_append, or_assoc, mem_ite_nil, Bool.or_eq_true, Bool.and_eq_true, isRegularLike_iff,
    isComponentLike_iff, customTag_iff, form_beq, Bool.not_eq_true', List.mem_flatMap, List.mem_filterMap,
    mem_plainAttrs, List.mem_singleton, mem_xwarn]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ Iff.rfl)))))
  · refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    rw [← invalidName_iff]
    by_cases h : invalidAttrName a.name = true
    · rw [ite_eq_left h, and_iff_right h]; exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun h => (nomatch h), fun h' => absurd h'.1 h⟩
  · refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    rw [← illegalColon_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
  · refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    simp only [beq_iff_eq]
  · refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    unfold QuotedExpression
    split
    · rename_i q ex sp hv
      rw [mem_ite_nil, mem_xwarn, quote_beq, hv]
      refine and_congr_left' ⟨fun h => ⟨_, _, _, rfl, h⟩, ?_⟩
      rintro ⟨_, _, _, h1, h2⟩; cases h1; exact h2
    · rename_i hv
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨⟨q, ex, sp, h1, -⟩, -⟩
      exact hv _ _ _ h1
  · simp only [and_assoc, Pkg02Markup06.ending_beq]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have h := notSelfClosable_iff e.name
    rw [← Bool.not_eq_true] at h
    simp only [Bool.or_eq_true, or_assoc] at h
    rw [← h]
    split
    · rename_i h; exact ⟨fun h => (nomatch h), fun h' => absurd h h'.1⟩
    · rename_i h; rw [mem_xwarn, and_iff_right h]
  · refine and_congr_right fun _ => ?_
    have hr : ∀ b, (y.x.refs.any fun r => r.binding.any (sameBinding b)) = false ↔
        ∀ r ∈ y.x.refs, ∀ b', r.binding = some b' → ¬ (b.name = b'.name ∧ b.span = b'.span) := by
      intro b
      rw [← Bool.not_eq_true, List.any_eq_true, not_exists]
      refine forall_congr' fun r => ?_
      rw [not_and]
      refine imp_congr_right fun _ => ?_
      rw [Option.any_eq_true, not_exists]
      refine forall_congr' fun b' => ?_
      rw [not_and]
      refine imp_congr_right fun _ => ?_
      unfold sameBinding
      rw [Bool.and_eq_true, beq_iff_eq, span_beq]
    unfold UnusedImport
    split
    · rename_i b hb
      rw [mem_ite_nil, mem_xwarn, hr]
      simp only [beq_iff_eq, hb, Option.some.injEq, exists_eq_left', and_assoc]
    · rename_i hb
      simp [hb]

/-! ## The rules of `Ctx.elementDiags` -/

theorem mem_bwarn {ign : List String} {k : Code} {s : Span} {d : Diagnostic} :
    d ∈ Ctx.warn ign k s ↔ k.name ∉ ign ∧ d = diag k s := by
  unfold Ctx.warn
  split
  · rename_i h
    simp [List.contains_iff_mem.mp h]
  · rename_i h
    rw [List.contains_iff_mem] at h
    simp [h]

/-- The two rules that `Clean.watched` lists (attr.warning.avoid-is, markup.textarea.value-conflict). -/
theorem mem_two (x : Ctx) (v : FragVisit) (ign : List String) (e : Element) (d : Diagnostic)
    (hw : Clean.watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔
      (∃ a, .attribute a ∈ e.attributes ∧ (RegularLike e ∧ a.name = "is") ∧
        Code.name .attribute_avoid_is ∉ ign ∧ d = diag .attribute_avoid_is a.span) ∨
      (e.form = .regular ∧ e.name = "textarea" ∧ (∃ a, .attribute a ∈ e.attributes ∧ a.name = "value") ∧
        e.children ≠ []) ∧ d = diag .textarea_invalid_content e.span := by
  have no : ∀ {l : List Diagnostic}, Clean.Clean l → d ∉ l := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hdir := no (Clean.clean_directiveDiags e)
  have hleg := no (Clean.clean_legacyElementDiags x v ign e)
  unfold Ctx.elementDiags
  dsimp only
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append,
    or_iff_left hleg, or_iff_left hdir]
  refine (or_iff_left (no ?_)).trans ?_
  · clean0207
  refine or_congr ?_ (mem_ite_nil.trans (and_congr ?_ List.mem_singleton))
  · refine (or_iff_left (no ?_)).trans ?_
    · clean0207
    refine (or_iff_left (no ?_)).trans ?_
    · clean0207
    refine List.mem_append.trans ((or_iff_right (no ?_)).trans ?_)
    · clean0207
    refine List.mem_flatMap.trans (exists_congr fun a => ?_)
    refine (and_congr_left' mem_attrs).trans (and_congr_right fun _ => ?_)
    refine List.mem_append.trans ((or_iff_left (no ?_)).trans ?_)
    · clean0207
    refine List.mem_append.trans ((or_iff_right (no ?_)).trans ?_)
    · clean0207
    rw [mem_ite_nil, mem_bwarn, Bool.and_eq_true, isRegularLike_iff, beq_iff_eq]
  · simp only [Bool.and_eq_true, form_beq, beq_iff_eq, List.any_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, List.isEmpty_iff, and_assoc, ne_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left' ?_
    exact exists_congr fun a => and_congr_left' mem_attrs

/-! ## One element -/

/-- The severity of a code tells whether a comment can ignore it (markup.ignore.suppress). -/
def Shown (ign : List String) (k : AnyCode) : Prop := k.severity = .warning → k.name ∉ ign

theorem finding_code {y : XCtx} {anc : List Anc} {env : Env} {e : Element} {k : AnyCode} {s : Span}
    (h : Finding y anc env e k s) : markupCode k = true := by cases h <;> rfl

theorem mem_ofBase {l : List Diagnostic} {d : XDiagnostic} :
    d ∈ l.map XDiagnostic.ofBase ↔ ∃ k, d.code = .base k ∧ diag k d.span ∈ l := by
  obtain ⟨k, s⟩ := d
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k', s'⟩, h, he⟩; cases he; exact ⟨_, rfl, h⟩
  · rintro ⟨k', rfl, h⟩; exact ⟨_, h, rfl⟩

/-- **The rules of one element are the requirements** (attr.name.invalid, attr.unquoted-sequence,
    attr.sequence-expression, attr.warning.illegal-colon, attr.warning.property-name,
    attr.warning.avoid-is, attr.warning.quoted, markup.textarea.value-conflict,
    markup.warning.self-closing, markup.warning.component-name-lowercase, markup.classify.special): the
    model reports a diagnostic for an element exactly when a requirement of the package asks for it
    (`Finding`) and, if it is a warning, no HTML comment ignores its code. -/
theorem mem_markupDiags (y : XCtx) (v : FragVisit) (ign : List String) (e : Element) (d : XDiagnostic) :
    d ∈ y.markupDiags v ign e ↔ Finding y v.ancestors v.env e d.code d.span ∧ Shown ign d.code := by
  unfold XCtx.markupDiags
  cases hx : Ctx.isSlotElement v.ancestors e || Ctx.isTitleElement v.ancestors e with
  | true =>
    have h1 : ¬ Regular (ancOf (.element e)) v.ancestors := fun h => by rw [((regular_iff _ _).mp h).2] at hx; cases hx
    have h2 : ¬ Host v.ancestors e := fun h => by rw [((host_iff _ _).mp h).2] at hx; cases hx
    have hf : e.form = .regular := Decidable.byContradiction fun h => by rw [exempt_form h] at hx; cases hx
    have h3 : ¬ ComponentLike e := by rintro (h | h | h) <;> rw [hf] at h <;> cases h
    have h4 : ¬ (Host v.ancestors e ∨ ComponentLike e) := by rintro (h | h) <;> first | exact h2 h | exact h3 h
    simp only [ite_true, List.not_mem_nil, false_iff]
    rintro ⟨h, -⟩
    generalize d.code = k at h
    generalize d.span = s at h
    cases h <;> first
      | (exact h1 ‹_›; done)
      | (exact h2 ‹_›; done)
      | (exact h3 ‹_›; done)
      | (exact h4 ‹_›; done)
      | (rename_i h _ _ _; rcases h with h | h <;> first | exact h3 h | exact h1 h.2)
      | (rename_i h; rw [hf] at h; cases h)
  | false =>
    have hr : Regular (ancOf (.element e)) v.ancestors ↔ e.form = .regular := by rw [regular_iff, hx]; simp
    have hh : Host v.ancestors e ↔ RegularLike e := by rw [host_iff, hx]; simp
    have hslot : Ctx.isSlotElement v.ancestors e = false := (Bool.or_eq_false_iff.mp hx).1
    obtain ⟨k, s⟩ := d
    simp only [Bool.false_eq_true, ite_false]
    rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter, mem_elementDiags, mem_elementDiags,
      mem_ofBase]
    simp only [List.mem_filter]
    have hc : ComponentLike (dropThis e) ↔ ComponentLike e := Iff.rfl
    constructor
    · rintro ((⟨h, hq⟩ | ⟨h, hq⟩) | ⟨k, rfl, h, hb⟩)
      · rcases h with ⟨h1, a, ha, hn, hd⟩ | ⟨h1, a, ha, hn, hw, hd⟩ | ⟨h1, a, ha, hn, hw, hd⟩ | ⟨h1, a, ha, hn, hw, hd⟩ |
          ⟨h1, hn, hw, hd⟩ | ⟨h1, hn, hw, hd⟩ | ⟨h1, hd⟩ <;> cases hd
        · exact ⟨.name (hh.mpr h1) ha hn, fun h => by cases h⟩
        · exact ⟨.colon (h1.imp hh.mpr id) ha hn, fun _ => hw⟩
        · exact ⟨.property (hh.mpr h1) ha hn, fun _ => hw⟩
        · cases hq
        · exact ⟨.selfClosing (hr.mpr h1.1) h1.2.2 hn, fun _ => hw⟩
        · exact ⟨.lowercase (hr.mpr h1) hn, fun _ => hw⟩
        · exact ⟨.unknown h1, fun h => by cases h⟩
      · rcases h with ⟨h1, a, ha, hn, hd⟩ | ⟨h1, a, ha, hn, hw, hd⟩ | ⟨h1, a, ha, hn, hw, hd⟩ | ⟨h1, a, ha, hn, hw, hd⟩ |
          ⟨h1, hn, hw, hd⟩ | ⟨h1, hn, hw, hd⟩ | ⟨h1, hd⟩ <;> cases hd <;> try cases hq
        obtain ⟨ha, ht⟩ := mem_dropThis.mp ha
        rw [customTag_dropThis] at h1
        exact ⟨.quoted h1.1 (h1.2.imp hc.mp fun h => ⟨h, hr.mpr h.1⟩) ha ht hn, fun _ => hw⟩
      · by_cases hw : Clean.watched k = true
        · rcases (mem_two _ _ _ _ (diag k s) hw).mp h with ⟨a, ha, h1, hi, hd⟩ | ⟨h1, hd⟩ <;> cases hd
          · exact ⟨.avoidIs (hh.mpr h1.1) ha h1.2, fun _ => hi⟩
          · exact ⟨.textarea (hr.mpr h1.1) h1.2.1 h1.2.2.2 h1.2.2.1, fun h => by cases h⟩
        · have hw' : watched k = true := by
            cases k <;> first | rfl | (cases hb; done) | exact absurd rfl hw
          have h := (mem_elementDiags_iff y.x v ign e (diag k s) hw').mp h
          generalize hd : diag k s = d at h
          cases h with
          | directive => cases hd; cases hb
          | modifiers => cases hd; cases hb
          | unquoted h1 h2 ha ht hv => cases hd; exact ⟨.unquoted h1 (h2.imp hh.mpr id) ha ht hv, fun h => by cases h⟩
          | sequence h1 h2 ha ht hv => cases hd; exact ⟨.sequence h1 (h2.imp hh.mpr id) ha ht hv, fun h => by cases h⟩
          | attach h1 ha hv => cases hd; exact ⟨.attach h1 ha hv, fun h => by cases h⟩
    · rintro ⟨h, hs⟩
      cases h with
      | name h1 ha hn => exact .inl (.inl ⟨.inl ⟨hh.mp h1, _, ha, hn, rfl⟩, rfl⟩)
      | colon h1 ha hn => exact .inl (.inl ⟨.inr (.inl ⟨h1.imp hh.mp id, _, ha, hn, hs rfl, rfl⟩), rfl⟩)
      | property h1 ha hn => exact .inl (.inl ⟨.inr (.inr (.inl ⟨hh.mp h1, _, ha, hn, hs rfl, rfl⟩)), rfl⟩)
      | quoted h0 h1 ha ht hv =>
        refine .inl (.inr ⟨.inr (.inr (.inr (.inl ⟨⟨h0, ?_⟩, _, mem_dropThis.mpr ⟨ha, ht⟩, hv, hs rfl, rfl⟩))), rfl⟩)
        rw [customTag_dropThis]; exact h1.imp hc.mpr And.left
      | selfClosing h1 he hn =>
        exact .inl (.inl ⟨.inr (.inr (.inr (.inr (.inl ⟨⟨hr.mp h1, hslot, he⟩, hn, hs rfl, rfl⟩)))), rfl⟩)
      | lowercase h1 hn => exact .inl (.inl ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨hr.mp h1, hn, hs rfl, rfl⟩))))), rfl⟩)
      | unknown h1 => exact .inl (.inl ⟨.inr (.inr (.inr (.inr (.inr (.inr ⟨h1, rfl⟩))))), rfl⟩)
      | unquoted h0 h1 ha ht hv =>
        exact .inr ⟨_, rfl, (mem_elementDiags_iff _ _ _ _ _ rfl).mpr (.unquoted h0 (h1.imp hh.mp id) ha ht hv), rfl⟩
      | sequence h0 h1 ha ht hv =>
        exact .inr ⟨_, rfl, (mem_elementDiags_iff _ _ _ _ _ rfl).mpr (.sequence h0 (h1.imp hh.mp id) ha ht hv), rfl⟩
      | attach h1 ha hv => exact .inr ⟨_, rfl, (mem_elementDiags_iff _ _ _ _ _ rfl).mpr (.attach h1 ha hv), rfl⟩
      | avoidIs h1 ha hn =>
        exact .inr ⟨_, rfl, (mem_two _ _ _ _ _ rfl).mpr (.inl ⟨_, ha, ⟨hh.mp h1, hn⟩, hs rfl, rfl⟩), rfl⟩
      | textarea h1 h2 h3 h4 =>
        exact .inr ⟨_, rfl, (mem_two _ _ _ _ _ rfl).mpr (.inr ⟨⟨hr.mp h1, h2, h4, h3⟩, rfl⟩), rfl⟩

end Pkg02Markup07

end SvelteStatic
