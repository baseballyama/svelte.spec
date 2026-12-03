/-
  Annex D.7 (SvelteSSR): parsing the serialization of a DOM gives back the DOM
  (sec-annex-d-ssr-theorems).

  `parse_serialize`: for every list of nodes that satisfies `wfList` (sec-annex-d-ssr-parse),
  `parseHtml (serList ns) = ns`. `tokens_escText` and `tokens_startTag` state the escaping
  safety of text and attribute values (text.server.escape, attr.server.escape): the
  serialization of a text is read as character tokens only, and a start tag with any attribute
  values is read as one start tag token with exactly those attributes.
-/
import SvelteSSR.Parse

namespace SvelteSSR

open SvelteRender (Ns)

/-! ## Serializable DOMs -/

/-- The string has no U+0000 (which the HTML parser drops from text and replaces in attribute
    values, so that no serialization can express it) (sec-annex-d-ssr-simplifications). -/
def noNul (s : Str) : Bool := !s.contains '\x00'

/-- A code point of a comment of the model: not `-`, `>`, `<`, U+0000 or U+000D (sec-annex-d-ssr-parse). -/
def commentCharOK (c : Char) : Bool :=
  c != '-' && c != '>' && c != '<' && c != '\x00' && c != '\r'

/-- The data of a comment that the model can serialize (the hydration markers,
    sec-annex-d-ssr-markers). -/
def commentOK (d : Str) : Bool := d.all commentCharOK

/-- A code point of the content of a raw text element of the model: not `<`, U+0000 or U+000D (sec-annex-d-ssr-parse). -/
def rawCharOK (c : Char) : Bool := c != '<' && c != '\x00' && c != '\r'

/-- The content of a raw text element that the model can serialize: non-empty, made of
    `rawCharOK` code points (markup.element.server-raw, sec-raw-text-elements). -/
def rawOK (d : Str) : Bool := !d.isEmpty && d.all rawCharOK

/-- The attributes of an element that the model can serialize: valid names, pairwise distinct,
    and values without U+0000 (attr.server.serialize, attr.server.escape). -/
def attrsOK (as : List (Str × Str)) : Bool :=
  as.all (fun a => attrNameOK a.1 && noNul a.2) && decide (as.map Prod.fst).Nodup

/-- The attributes of an element of namespace `ns` that the model can serialize: `attrsOK`, and
    names that `nsAttrOK` admits in the namespace (sec-annex-d-ssr-parse). -/
def attrsOKIn (ns : Ns) (as : List (Str × Str)) : Bool :=
  attrsOK as && as.all (fun a => nsAttrOK ns a.1)

/-- The children of a raw text element of the model: none, or one text node (sec-annex-d-ssr-parse). -/
def rawKids {L : Type} : List (DNode L) → Bool
  | [] => true
  | [.text d] => rawOK d
  | _ => false

/-- Whether a list of nodes starts with a text node (sec-annex-d-ssr-parse). -/
def headIsText {L : Type} : List (DNode L) → Bool
  | t :: _ => t.isText
  | [] => false

/-- The elements that the model admits in content of kind `c` (sec-annex-d-ssr-parse): in HTML
    content, the HTML elements of `safeName`, an `svg` element of the SVG namespace and a `math`
    element of the MathML namespace (ns.element); in SVG content, the SVG elements of `svgNames`;
    in MathML content, the MathML elements of `mathNames`; none in the content of a MathML text
    integration point. -/
def elemOK (c : Ctx) (ns : Ns) (n : Str) : Bool :=
  match c, ns with
  | .html, .html => safeName n
  | .html, .svg => n == svgName
  | .html, .mathml => n == mathName
  | .svg, .svg => svgNames.contains n
  | .mathml, .mathml => mathNames.contains n
  | _, _ => false

mutual
/-- A node that the model can serialize and parse back in content of kind `c`
    (sec-annex-d-ssr-parse): a non-empty text without U+0000; a comment with `commentOK` data; an
    element without listeners that `elemOK` admits, with `attrsOKIn` attributes, no children if it
    is a void element of HTML, a `rawKids` content if it is a raw text element of HTML, and
    serializable children in the content of its kind (`childCtx`) otherwise. The markup of an HTML
    tag is not part of it. -/
def wfNode {L : Type} (c : Ctx) : DNode L → Bool
  | .text d => !d.isEmpty && noNul d
  | .comment d => commentOK d
  | .element ns n as ls cs =>
    ls.isEmpty && elemOK c ns n && attrsOKIn ns as &&
      (if voidIn ns n then cs.isEmpty else if rawIn ns n then rawKids cs
       else wfList (childCtx ns n) cs)
  | .raw _ => false

/-- A list of serializable nodes in which no two text nodes are adjacent (the parser merges
    adjacent text) (sec-annex-d-ssr-parse). -/
def wfList {L : Type} (c : Ctx) : List (DNode L) → Bool
  | [] => true
  | t :: ts => wfNode c t && wfList c ts && !(t.isText && headIsText ts)
end

/-! ## The tokens of a DOM -/

mutual
/-- The tokens that the tokenizer reads from the serialization of a node (sec-annex-d-ssr-theorems):
    the tag names are lowercased by the tokenizer. -/
def toksNode {L : Type} : DNode L → List Token
  | .text d => d.map .char
  | .comment d => [.comment d]
  | .element ns n as _ cs =>
    .startTag (lowerS n) as false ::
      (if voidIn ns n then []
       else (if rawIn ns n then (rawText cs).map .char
             else (preLF ns n cs).map .char ++ toksList cs) ++
         [.endTag (lowerS n)])
  | .raw _ => []

/-- The tokens of a list of nodes (sec-annex-d-ssr-theorems). -/
def toksList {L : Type} : List (DNode L) → List Token
  | [] => []
  | t :: ts => toksNode t ++ toksList ts
end

/-! ## Tokenizer: general lemmas -/

theorem steps_nil (s : St) : steps s [] = (s, []) := rfl

theorem steps_cons (s : St) (c : Char) (cs : Str) :
    steps s (c :: cs) = ((steps (step s c).1 cs).1, (step s c).2 ++ (steps (step s c).1 cs).2) :=
  rfl

theorem steps_append (s : St) (a b : Str) :
    steps s (a ++ b) =
      ((steps (steps s a).1 b).1, (steps s a).2 ++ (steps (steps s a).1 b).2) := by
  induction a generalizing s with
  | nil => simp [steps_nil]
  | cons c a ih => simp [steps_cons, ih, List.append_assoc]

theorem steps_append_of {s s1 s2 : St} {a b : Str} {o1 o2 : List Token}
    (h1 : steps s a = (s1, o1)) (h2 : steps s1 b = (s2, o2)) :
    steps s (a ++ b) = (s2, o1 ++ o2) := by
  rw [steps_append, h1]; simp [h2]

theorem steps_one (s : St) (c : Char) : steps s [c] = step s c := by
  simp [steps_cons, steps_nil]

theorem steps_single_of {s s1 : St} {c : Char} {o1 : List Token}
    (h1 : step s c = (s1, o1)) : steps s [c] = (s1, o1) := by
  rw [steps_one]; exact h1

theorem steps_cons_of {s s1 s2 : St} {c : Char} {b : Str} {o1 o2 : List Token}
    (h1 : step s c = (s1, o1)) (h2 : steps s1 b = (s2, o2)) :
    steps s (c :: b) = (s2, o1 ++ o2) := by
  rw [steps_cons, h1]; simp [h2]

/-! ## Character classes -/

theorem lower_of_isAttrChar (c : Char) (h : isAttrChar c = true) : lowerC c = c := by
  simp only [lowerC, Char.toLower]
  simp [isAttrChar, isLowerAlpha, isDigitC, Char.le_def] at h
  split
  · rename_i h1
    simp [UInt32.le_iff_toNat_le] at h1 h
    rcases h with ((((h | h) | h) | h) | h) | h
    · omega
    · omega
    · subst h; simp at h1
    · subst h; simp at h1
    · subst h; simp at h1
    · subst h; simp at h1
  · rfl

theorem isAttrChar_of_isNameChar (c : Char) (h : isNameChar c = true) : isAttrChar c = true := by
  simp [isNameChar, isAttrChar] at *
  rcases h with (h | h) | h <;> simp [h]

/-- The code points that an attribute name of the model cannot contain. -/
theorem attrChar_facts (c : Char) (h : isAttrChar c = true) :
    isWS c = false ∧ c ≠ '/' ∧ c ≠ '>' ∧ c ≠ '\x00' ∧ c ≠ '=' ∧ c ≠ '\r' ∧ c ≠ '&' ∧
      c ≠ '<' ∧ c ≠ '"' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hw : isWS c
    · rfl
    · simp [isWS] at hw
      rcases hw with ((hw | hw) | hw) | hw <;> subst hw <;> simp [isAttrChar, isLowerAlpha, isDigitC] at h
  all_goals (rintro rfl; simp [isAttrChar, isLowerAlpha, isDigitC] at h)

theorem nameChar_facts (c : Char) (h : isNameChar c = true) :
    isWS c = false ∧ c ≠ '/' ∧ c ≠ '>' ∧ c ≠ '\x00' ∧ c ≠ '=' ∧ c ≠ '\r' ∧ c ≠ '&' ∧
      c ≠ '<' ∧ c ≠ '"' :=
  attrChar_facts c (isAttrChar_of_isNameChar c h)

theorem isAlpha_of_isLowerAlpha (c : Char) (h : isLowerAlpha c = true) : c.isAlpha = true := by
  simp [isLowerAlpha, Char.isAlpha, Char.isLower, Char.le_def] at *
  simp [h]

theorem nameCharU_facts (c : Char) (h : isNameCharU c = true) :
    isWS c = false ∧ c ≠ '/' ∧ c ≠ '>' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hw : isWS c
    · rfl
    · simp [isWS] at hw
      rcases hw with ((hw | hw) | hw) | hw <;> subst hw <;>
        simp [isNameCharU, isNameChar, isUpperAlpha, isLowerAlpha, isDigitC] at h
  all_goals (rintro rfl; simp [isNameCharU, isNameChar, isUpperAlpha, isLowerAlpha, isDigitC] at h)

theorem isNameCharU_of_isNameChar (c : Char) (h : isNameChar c = true) : isNameCharU c = true := by
  simp [isNameCharU, h]

theorem lower_of_isNameChar (c : Char) (h : isNameChar c = true) : lowerC c = c :=
  lower_of_isAttrChar c (isAttrChar_of_isNameChar c h)

theorem lowerS_of_all_nameChar (n : Str) (h : n.all isNameChar = true) : lowerS n = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [lowerS, lower_of_isNameChar c h.1]
    exact ih h.2

theorem lowerS_of_nameOK (n : Str) (h : nameOK n = true) : lowerS n = n := by
  match n, h with
  | c :: n', h =>
    simp only [nameOK, Bool.and_eq_true] at h
    exact lowerS_of_all_nameChar _ h.2

theorem nameOKU_of_nameOK (n : Str) (h : nameOK n = true) : nameOKU n = true := by
  match n, h with
  | c :: n', h =>
    simp only [nameOK, Bool.and_eq_true, List.all_cons] at h
    simp only [nameOKU, h.1, Bool.true_or, Bool.true_and, List.all_cons,
      isNameCharU_of_isNameChar c h.2.1, List.all_eq_true]
    intro x hx
    exact isNameCharU_of_isNameChar x (List.all_eq_true.mp h.2.2 x hx)

theorem isAlpha_of_start (c : Char) (h : (isLowerAlpha c || isUpperAlpha c) = true) :
    c.isAlpha = true := by
  simp [isLowerAlpha, isUpperAlpha, Char.isAlpha, Char.isLower, Char.isUpper, Char.le_def] at *
  rcases h with h | h <;> simp [h]

/-! ## Tokenizer: text -/

theorem step_data_plain (c : Char) (h1 : c ≠ '&') (h2 : c ≠ '<') :
    step .data c = (.data, [.char c]) := by
  simp [step, stepData, h1, h2]

theorem steps_data_escTextC (c : Char) : steps .data (escTextC c) = (.data, [.char c]) := by
  unfold escTextC
  split
  · subst_vars; rfl
  · split
    · subst_vars; rfl
    · split
      · subst_vars; rfl
      · rename_i h1 h2 _
        rw [steps_one, step_data_plain c h1 h2]

theorem steps_data_escText (d : Str) : steps .data (escText d) = (.data, d.map .char) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
    rw [this, steps_append_of (steps_data_escTextC c) ih]
    rfl

/-! ## Tokenizer: character references in attribute values -/

theorem steps_charRef_amp (r : Ret) :
    steps (.charRef [] r) ['a', 'm', 'p', ';'] = ((r.flush ['&']).1.toSt, (r.flush ['&']).2) := by
  have h1 : step (.charRef [] r) 'a' = (.charRef ['a'] r, []) := rfl
  have h2 : step (.charRef ['a'] r) 'm' = (.charRef ['a', 'm'] r, []) := rfl
  have h3 : step (.charRef ['a', 'm'] r) 'p' = (.charRef ['a', 'm', 'p'] r, []) := rfl
  have h4 : step (.charRef ['a', 'm', 'p'] r) ';' = ((r.flush ['&']).1.toSt, (r.flush ['&']).2) :=
    rfl
  simp [steps_cons, steps_nil, h1, h2, h3, h4]

theorem steps_charRef_lt (r : Ret) :
    steps (.charRef [] r) ['l', 't', ';'] = ((r.flush ['<']).1.toSt, (r.flush ['<']).2) := by
  have h1 : step (.charRef [] r) 'l' = (.charRef ['l'] r, []) := rfl
  have h2 : step (.charRef ['l'] r) 't' = (.charRef ['l', 't'] r, []) := rfl
  have h3 : step (.charRef ['l', 't'] r) ';' = ((r.flush ['<']).1.toSt, (r.flush ['<']).2) := rfl
  simp [steps_cons, steps_nil, h1, h2, h3]

theorem steps_charRef_quot (r : Ret) :
    steps (.charRef [] r) ['q', 'u', 'o', 't', ';'] =
      ((r.flush ['"']).1.toSt, (r.flush ['"']).2) := by
  have h1 : step (.charRef [] r) 'q' = (.charRef ['q'] r, []) := rfl
  have h2 : step (.charRef ['q'] r) 'u' = (.charRef ['q', 'u'] r, []) := rfl
  have h3 : step (.charRef ['q', 'u'] r) 'o' = (.charRef ['q', 'u', 'o'] r, []) := rfl
  have h4 : step (.charRef ['q', 'u', 'o'] r) 't' = (.charRef ['q', 'u', 'o', 't'] r, []) := rfl
  have h5 : step (.charRef ['q', 'u', 'o', 't'] r) ';' =
      ((r.flush ['"']).1.toSt, (r.flush ['"']).2) := rfl
  simp [steps_cons, steps_nil, h1, h2, h3, h4, h5]

theorem steps_charRef_cr (r : Ret) :
    steps (.charRef [] r) ['#', '1', '3', ';'] = ((r.flush ['\r']).1.toSt, (r.flush ['\r']).2) := by
  have h1 : step (.charRef [] r) '#' = (.charRef ['#'] r, []) := rfl
  have h2 : step (.charRef ['#'] r) '1' = (.charRef ['#', '1'] r, []) := rfl
  have h3 : step (.charRef ['#', '1'] r) '3' = (.charRef ['#', '1', '3'] r, []) := rfl
  have h4 : step (.charRef ['#', '1', '3'] r) ';' =
      ((r.flush ['\r']).1.toSt, (r.flush ['\r']).2) := rfl
  simp [steps_cons, steps_nil, h1, h2, h3, h4]

theorem TagB.appValue_append (t : TagB) (a b : Str) :
    (t.appValue a).appValue b = t.appValue (a ++ b) := by
  rcases t with ⟨e, n, as, cur⟩
  cases cur with
  | none => rfl
  | some p => rcases p with ⟨x, y⟩; simp [TagB.appValue]

theorem TagB.appValue_nil (t : TagB) : t.appValue [] = t := by
  rcases t with ⟨e, n, as, cur⟩
  cases cur with
  | none => rfl
  | some p => rcases p with ⟨x, y⟩; simp [TagB.appValue]

theorem step_dq_amp (t : TagB) : step (.attrValue .dq t) '&' = (.charRef [] (.attr .dq t), []) := by
  simp [step, stepAttrValue, stepQuoted]

theorem steps_dq_escAttrC (t : TagB) (c : Char) (hc : c ≠ '\x00') :
    steps (.attrValue .dq t) (escAttrC c) = (.attrValue .dq (t.appValue [c]), []) := by
  unfold escAttrC
  split
  · subst_vars
    rw [ampRef, steps_cons_of (step_dq_amp t) (steps_charRef_amp _)]
    rfl
  · split
    · subst_vars
      rw [quotRef, steps_cons_of (step_dq_amp t) (steps_charRef_quot _)]
      rfl
    · split
      · subst_vars
        rw [ltRef, steps_cons_of (step_dq_amp t) (steps_charRef_lt _)]
        rfl
      · split
        · subst_vars
          rw [crRef, steps_cons_of (step_dq_amp t) (steps_charRef_cr _)]
          rfl
        · rename_i h1 h2 h3 _
          rw [steps_one]
          simp [step, stepAttrValue, stepQuoted, h1, h2, hc]

theorem steps_dq_escAttr (t : TagB) (v : Str) (hv : noNul v = true) :
    steps (.attrValue .dq t) (escAttr v) = (.attrValue .dq (t.appValue v), []) := by
  induction v generalizing t with
  | nil => simp [escAttr, steps_nil, TagB.appValue_nil]
  | cons c v ih =>
    simp [noNul] at hv
    have h1 : c ≠ '\x00' := fun h => hv.1 (h ▸ rfl)
    have h2 : noNul v = true := by simp [noNul]; exact hv.2
    have : escAttr (c :: v) = escAttrC c ++ escAttr v := by simp [escAttr]
    rw [this, steps_append_of (steps_dq_escAttrC t c h1) (ih _ h2), TagB.appValue_append]
    rfl

/-! ## Tokenizer: names and attributes -/

theorem steps_tagName (t : TagB) (n : Str) (h : n.all isNameCharU = true) :
    steps (.tagName t) n = (.tagName { t with name := t.name ++ lowerS n }, []) := by
  induction n generalizing t with
  | nil => simp [steps_nil, lowerS]
  | cons c n ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hw, h1, h2, h3, -⟩ := nameCharU_facts c h.1
    have hs : step (.tagName t) c = (.tagName { t with name := t.name ++ [lowerC c] }, []) := by
      simp [step, stepTagName, hw, h1, h2, h3]
    rw [steps_cons_of hs (ih _ h.2)]
    simp [lowerS]

theorem steps_attrName (t : TagB) (n v k : Str) (h : k.all isAttrChar = true) :
    steps (.attrName { t with cur := some (n, v) }) k =
      (.attrName { t with cur := some (n ++ k, v) }, []) := by
  induction k generalizing n with
  | nil => simp [steps_nil]
  | cons c k ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hw, h1, h2, h3, h4, -⟩ := attrChar_facts c h.1
    have hl : lowerC c = c := lower_of_isAttrChar c h.1
    have hs : step (.attrName { t with cur := some (n, v) }) c =
        (.attrName { t with cur := some (n ++ [c], v) }, []) := by
      simp [step, stepAttrName, hw, h1, h2, h3, h4, hl, TagB.appName]
    rw [steps_cons_of hs (ih _ h.2)]
    simp

theorem TagB.commit_cur (t : TagB) : t.commit.cur = none := by
  rcases t with ⟨e, n, as, cur⟩
  cases cur <;> rfl

theorem TagB.commit_isEnd (t : TagB) : t.commit.isEnd = t.isEnd := by
  rcases t with ⟨e, n, as, cur⟩
  cases cur <;> rfl

theorem TagB.commit_name (t : TagB) : t.commit.name = t.name := by
  rcases t with ⟨e, n, as, cur⟩
  cases cur <;> rfl

/-- One serialized attribute, read from the before attribute name state. -/
theorem steps_attr (t : TagB) (k v : Str) (hk : attrNameOK k = true) (hv : noNul v = true) :
    steps (.beforeAttrName t) (k ++ '=' :: '"' :: escAttr v ++ ['"']) =
      (.afterAttrValueQuoted { t.commit with cur := some (k, v) }, []) := by
  match k, hk with
  | c :: k', hk =>
    simp only [attrNameOK, Bool.and_eq_true, List.all_cons] at hk
    obtain ⟨hc0, hc, hk'⟩ := hk
    obtain ⟨hw, h1, h2, -⟩ := attrChar_facts c hc
    have hl : lowerC c = c := lower_of_isAttrChar c hc
    have s1 : step (.beforeAttrName t) c =
        (.attrName { t.commit with cur := some ([c], []) }, []) := by
      simp [step, stepBeforeAttrName, hw, h1, h2, TagB.start, hl]
    have s2 := steps_attrName t.commit [c] [] k' hk'
    have s3 : step (.attrName { t.commit with cur := some (c :: k', []) }) '=' =
        (.beforeAttrValue { t.commit with cur := some (c :: k', []) }, []) := by
      simp [step, stepAttrName, isWS]
    have s4 : step (.beforeAttrValue { t.commit with cur := some (c :: k', []) }) '"' =
        (.attrValue .dq { t.commit with cur := some (c :: k', []) }, []) := by
      simp [step, stepBeforeAttrValue, isWS]
    have s5 := steps_dq_escAttr { t.commit with cur := some (c :: k', []) } v hv
    have s6 : step (.attrValue .dq ({ t.commit with cur := some (c :: k', []) }.appValue v)) '"' =
        (.afterAttrValueQuoted { t.commit with cur := some (c :: k', v) }, []) := by
      simp [step, stepAttrValue, stepQuoted, TagB.appValue]
    have e : (c :: k') ++ '=' :: '"' :: escAttr v ++ ['"'] =
        c :: (k' ++ ('=' :: '"' :: (escAttr v ++ ['"']))) := by simp
    rw [e, steps_cons_of s1 (steps_append_of s2 (steps_cons_of s3 (steps_cons_of s4
      (steps_append_of s5 (steps_single_of s6)))))]
    simp

/-- The states in which a tag may continue with an attribute or end (sec-annex-d-ssr-theorems). -/
def tagRest : St → Option TagB
  | .tagName t => some t
  | .afterAttrValueQuoted t => some t
  | _ => none

theorem step_tagRest_space {s : St} {t : TagB} (h : tagRest s = some t) :
    step s ' ' = (.beforeAttrName t, []) := by
  match s, h with
  | .tagName _, h => simp [tagRest] at h; subst h; simp [step, stepTagName, isWS]
  | .afterAttrValueQuoted _, h => simp [tagRest] at h; subst h; simp [step, stepAfterQuoted, isWS]

theorem step_tagRest_gt {s : St} {t : TagB} (h : tagRest s = some t) :
    step s '>' = emit t false := by
  match s, h with
  | .tagName _, h => simp [tagRest] at h; subst h; simp [step, stepTagName, isWS]
  | .afterAttrValueQuoted _, h => simp [tagRest] at h; subst h; simp [step, stepAfterQuoted, isWS]

/-- The attributes of a start tag (sec-annex-d-ssr-parse). -/
def attrOK (a : Str × Str) : Bool := attrNameOK a.1 && noNul a.2

theorem steps_attrs (as : List (Str × Str)) (s : St) (t : TagB) (hs : tagRest s = some t)
    (h : as.all attrOK = true) :
    ∃ s' t', steps s (serAttrs as) = (s', []) ∧ tagRest s' = some t' ∧
      t'.commit.isEnd = t.isEnd ∧ t'.commit.name = t.name ∧
      t'.commit.attrs = as.foldl addAttr t.commit.attrs := by
  induction as generalizing s t with
  | nil => exact ⟨s, t, by simp [serAttrs, steps_nil], hs, TagB.commit_isEnd t, TagB.commit_name t, rfl⟩
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, attrOK] at h
    obtain ⟨⟨hk, hv⟩, h'⟩ := h
    let t1 : TagB := { t.commit with cur := some a }
    obtain ⟨s', t', e1, e2, e3, e4, e5⟩ := ih (.afterAttrValueQuoted t1) t1 rfl h'
    refine ⟨s', t', ?_, e2, ?_, ?_, ?_⟩
    · have : serAttrs (a :: as) = ' ' :: (a.1 ++ '=' :: '"' :: escAttr a.2 ++ ['"']) ++ serAttrs as := by
        simp [serAttrs, serAttr]
      rw [this, steps_append_of (steps_cons_of (step_tagRest_space hs) (steps_attr t a.1 a.2 hk hv)) e1]
      simp
    · rw [e3]; simp [t1, TagB.commit_isEnd]
    · rw [e4]; simp [t1, TagB.commit_name]
    · rw [e5]
      have hc : t1.commit.attrs = addAttr t.commit.attrs a := by
        simp [t1, TagB.commit]
      simp [hc]

theorem foldl_addAttr (acc as : List (Str × Str)) (h : ((acc ++ as).map Prod.fst).Nodup) :
    as.foldl addAttr acc = acc ++ as := by
  induction as generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    have hn : (acc.any fun b => b.1 == a.1) = false := by
      simp only [List.map_append, List.map_cons] at h
      have := (List.nodup_append.mp h).2.2
      simp only [List.any_eq_false, beq_iff_eq]
      intro b hb e
      exact this b.1 (List.mem_map.mpr ⟨b, hb, rfl⟩) a.1 (by simp) e
    have e : addAttr acc a = acc ++ [a] := by simp [addAttr, hn]
    rw [e, ih (acc ++ [a]) (by simpa using h)]
    simp

/-- A start tag of the model: one start tag token, with the lowercased name and exactly its
    attributes. -/
theorem steps_startTag (n : Str) (as : List (Str × Str)) (hn : nameOKU n = true)
    (ha : attrsOK as = true) :
    steps .data ('<' :: n ++ serAttrs as ++ ['>']) =
      ((if isRaw (lowerS n) then .raw (lowerS n) else .data), [.startTag (lowerS n) as false]) := by
  match n, hn with
  | c :: n', hn =>
    simp only [nameOKU, Bool.and_eq_true, List.all_cons] at hn
    obtain ⟨hc0, hc, hn'⟩ := hn
    have hal : c.isAlpha = true := isAlpha_of_start c hc0
    have hne1 : c ≠ '!' := by rintro rfl; simp [isLowerAlpha, isUpperAlpha] at hc0
    have hne2 : c ≠ '/' := by rintro rfl; simp [isLowerAlpha, isUpperAlpha] at hc0
    have s0 : step .data '<' = (.tagOpen, []) := rfl
    have s1 : step .tagOpen c = (.tagName ⟨false, [lowerC c], [], none⟩, []) := by
      simp [step, stepTagOpen, hne1, hne2, hal]
    have s2 := steps_tagName ⟨false, [lowerC c], [], none⟩ n' hn'
    have hln : [lowerC c] ++ lowerS n' = lowerS (c :: n') := by simp [lowerS]
    simp only [hln] at s2
    simp only [attrsOK, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨t', ⟨s', e1, e2, e3, e4, e5⟩⟩ :
        ∃ t' s', steps (.tagName ⟨false, lowerS (c :: n'), [], none⟩) (serAttrs as) = (s', []) ∧
          tagRest s' = some t' ∧ t'.commit.isEnd = false ∧ t'.commit.name = lowerS (c :: n') ∧
          t'.commit.attrs = as.foldl addAttr [] := by
      obtain ⟨s', t', h1, h2, h3, h4, h5⟩ :=
        steps_attrs as (.tagName ⟨false, lowerS (c :: n'), [], none⟩)
          ⟨false, lowerS (c :: n'), [], none⟩ rfl (by simpa [attrOK] using ha.1)
      exact ⟨t', s', h1, h2, h3, h4, h5⟩
    have e5' : t'.commit.attrs = as := by
      rw [e5, foldl_addAttr [] as (by simpa using ha.2)]; simp
    have s3 : step s' '>' = ((if isRaw (lowerS (c :: n')) then .raw (lowerS (c :: n')) else .data),
        [.startTag (lowerS (c :: n')) as false]) := by
      rw [step_tagRest_gt e2]
      simp [emit, e3, e4, e5']
    have e : '<' :: (c :: n') ++ serAttrs as ++ ['>'] = '<' :: c :: (n' ++ (serAttrs as ++ ['>'])) := by
      simp
    rw [e, steps_cons_of s0 (steps_cons_of s1 (steps_append_of s2 (steps_append_of (by simpa using e1)
      (steps_single_of s3))))]
    simp

/-- An end tag of the model: one end tag token with the lowercased name. -/
theorem steps_endTag (n : Str) (hn : nameOKU n = true) :
    steps .data ('<' :: '/' :: n ++ ['>']) = (.data, [.endTag (lowerS n)]) := by
  match n, hn with
  | c :: n', hn =>
    simp only [nameOKU, Bool.and_eq_true, List.all_cons] at hn
    obtain ⟨hc0, hc, hn'⟩ := hn
    have hal : c.isAlpha = true := isAlpha_of_start c hc0
    have s0 : step .data '<' = (.tagOpen, []) := rfl
    have s1 : step .tagOpen '/' = (.endTagOpen, []) := rfl
    have s2 : step .endTagOpen c = (.tagName ⟨true, [lowerC c], [], none⟩, []) := by
      simp [step, stepEndTagOpen, hal]
    have s3 := steps_tagName ⟨true, [lowerC c], [], none⟩ n' hn'
    have hln : [lowerC c] ++ lowerS n' = lowerS (c :: n') := by simp [lowerS]
    simp only [hln] at s3
    have s4 : step (.tagName ⟨true, lowerS (c :: n'), [], none⟩) '>' =
        (.data, [.endTag (lowerS (c :: n'))]) := by
      simp [step, stepTagName, isWS, emit, TagB.commit]
    have e : '<' :: '/' :: (c :: n') ++ ['>'] = '<' :: '/' :: c :: (n' ++ ['>']) := by simp
    rw [e, steps_cons_of s0 (steps_cons_of s1 (steps_cons_of s2 (steps_append_of s3
      (steps_single_of s4))))]
    simp

/-! ## Tokenizer: comments and raw text -/

theorem commentCharOK_facts (c : Char) (h : commentCharOK c = true) :
    c ≠ '-' ∧ c ≠ '>' ∧ c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp [commentCharOK] at h)

theorem rawCharOK_facts (c : Char) (h : rawCharOK c = true) :
    c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp [rawCharOK] at h)

theorem steps_comment_data (d acc : Str) (h : commentOK d = true) :
    steps (.comment acc) d = (.comment (acc ++ d), []) := by
  induction d generalizing acc with
  | nil => simp [steps_nil]
  | cons c d ih =>
    simp only [commentOK, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hc1, -, -, hc4, -⟩ := commentCharOK_facts c h.1
    have s : step (.comment acc) c = (.comment (acc ++ [c]), []) := by
      simp [step, stepComment, hc1, hc4]
    rw [steps_cons_of s (ih _ h.2)]
    simp

theorem steps_comment (d : Str) (h : commentOK d = true) :
    steps .data (['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']) = (.data, [.comment d]) := by
  have s0 : steps .data ['<', '!', '-', '-'] = (.commentStart [], []) := rfl
  have tail : ∀ acc, steps (.comment acc) ['-', '-', '>'] = (.data, [.comment acc]) := fun _ => rfl
  rw [List.append_assoc]
  refine steps_append_of s0 ?_
  match d, h with
  | [], _ => rfl
  | c :: d', h =>
    simp only [commentOK, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hc1, hc2, -, hc4, -⟩ := commentCharOK_facts c h.1
    have s1 : step (.commentStart []) c = (.comment [c], []) := by
      simp [step, stepCommentStart, stepComment, hc1, hc2, hc4]
    rw [List.cons_append, steps_cons_of s1 (steps_append_of (steps_comment_data d' [c] h.2) (tail _))]
    simp

theorem steps_raw (n d : Str) (h : d.all rawCharOK = true) :
    steps (.raw n) d = (.raw n, d.map .char) := by
  induction d with
  | nil => simp [steps_nil]
  | cons c d ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hc1, hc2, -⟩ := rawCharOK_facts c h.1
    have s : step (.raw n) c = (.raw n, [.char c]) := by
      simp [step, stepRaw, hc1, hc2]
    rw [steps_cons_of s (ih h.2)]
    simp

theorem steps_rawEnd (n : Str) (h : isRaw n = true) :
    steps (.raw n) ('<' :: '/' :: n ++ ['>']) = (.data, [.endTag n]) := by
  simp only [isRaw, rawNames, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

theorem isVoid_of_isRaw (n : Str) (h : isRaw n = true) : isVoid n = false := by
  simp only [isRaw, rawNames, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide

theorem isRaw_pre : isRaw preName = false := by decide

theorem steps_preLF {L : Type} (ns : Ns) (n : Str) (cs : List (DNode L)) :
    steps .data (preLF ns n cs) = (.data, (preLF ns n cs).map .char) := by
  unfold preLF; split <;> rfl

theorem rawText_ok {L : Type} (cs : List (DNode L)) (h : rawKids cs = true) :
    (rawText cs).all rawCharOK = true := by
  match cs, h with
  | [], _ => rfl
  | [.text d], h => simp [rawKids, rawOK] at h; simpa [rawText] using h.2

/-! ## Facts on the admitted names -/

theorem nameOK_of_safeName (n : Str) (h : safeName n = true) : nameOK n = true := by
  simp only [safeName, Bool.and_eq_true] at h; exact h.1

/-- Facts on the admitted SVG names: valid, in the case that the parser restores, not ending
    foreign content, not raw text elements for the tokenizer. -/
theorem svgNames_facts : ∀ m ∈ svgNames, nameOKU m = true ∧ adjustSvgTag (lowerS m) = m ∧
    breakoutNames.contains (lowerS m) = false ∧ isRaw (lowerS m) = false := by decide

/-- Facts on the admitted MathML names. -/
theorem mathNames_facts : ∀ m ∈ mathNames, nameOKU m = true ∧ lowerS m = m ∧
    breakoutNames.contains (lowerS m) = false ∧ isRaw (lowerS m) = false := by decide

theorem safe_ne (n : Str) (h : safeName n = true) : n ≠ svgName ∧ n ≠ mathName := by
  constructor <;> (rintro rfl; revert h; decide)

theorem isParserVoid_of_safe (n : Str) (h : safeName n = true) : isParserVoid n = isVoid n := by
  have hne : n ≠ commandName := by
    rintro rfl
    exact absurd h (by decide)
  simp [isParserVoid, hne]

/-- What the tokenizer and the tree construction use of an admitted element. -/
theorem elemOK_facts {c : Ctx} {ns : Ns} {n : Str} (h : elemOK c ns n = true) :
    nameOKU n = true ∧ (ns = .html → safeName n = true ∧ lowerS n = n) ∧
      (ns ≠ .html → isRaw (lowerS n) = false) := by
  match c, ns, h with
  | .html, .html, h =>
    simp only [elemOK] at h
    exact ⟨nameOKU_of_nameOK n (nameOK_of_safeName n h),
      fun _ => ⟨h, lowerS_of_nameOK n (nameOK_of_safeName n h)⟩, fun e => absurd rfl e⟩
  | .html, .svg, h =>
    simp only [elemOK, beq_iff_eq] at h
    subst h; exact ⟨by decide, fun e => Ns.noConfusion e, fun _ => by decide⟩
  | .html, .mathml, h =>
    simp only [elemOK, beq_iff_eq] at h
    subst h; exact ⟨by decide, fun e => Ns.noConfusion e, fun _ => by decide⟩
  | .svg, .svg, h =>
    simp only [elemOK, List.contains_iff_mem] at h
    obtain ⟨h1, -, -, h4⟩ := svgNames_facts n h
    exact ⟨h1, fun e => Ns.noConfusion e, fun _ => h4⟩
  | .mathml, .mathml, h =>
    simp only [elemOK, List.contains_iff_mem] at h
    obtain ⟨h1, -, -, h4⟩ := mathNames_facts n h
    exact ⟨h1, fun e => Ns.noConfusion e, fun _ => h4⟩
  | .svg, .html, h | .svg, .mathml, h | .mathml, .html, h | .mathml, .svg, h
  | .textOnly, _, h => simp [elemOK] at h

theorem voidIn_html {ns : Ns} {n : Str} (h : voidIn ns n = true) : ns = .html ∧ isVoid n = true := by
  cases ns <;> simp_all [voidIn]

theorem rawIn_html {ns : Ns} {n : Str} (h : rawIn ns n = true) : ns = .html ∧ isRaw n = true := by
  cases ns <;> simp_all [rawIn]

theorem attrsOK_of_In {ns : Ns} {as : List (Str × Str)} (h : attrsOKIn ns as = true) :
    attrsOK as = true := by
  simp only [attrsOKIn, Bool.and_eq_true] at h; exact h.1

/-! ## Tokenizer: nodes -/

theorem wfNode_element {L : Type} {c : Ctx} {ns : Ns} {n : Str} {as : List (Str × Str)}
    {ls : List L} {cs : List (DNode L)} (h : wfNode c (.element ns n as ls cs) = true) :
    ls = [] ∧ elemOK c ns n = true ∧ attrsOKIn ns as = true ∧
      (if voidIn ns n then cs.isEmpty else if rawIn ns n then rawKids cs
       else wfList (childCtx ns n) cs) = true := by
  simp only [wfNode, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

mutual
theorem steps_node {L : Type} : ∀ (c : Ctx) (t : DNode L), wfNode c t = true →
    steps .data (serNode t) = (.data, toksNode t)
  | _, .text d, _ => by simp only [serNode, toksNode]; exact steps_data_escText d
  | _, .comment d, h => by
    simp only [serNode, toksNode]; exact steps_comment d (by simpa [wfNode] using h)
  | _, .raw _, h => by simp [wfNode] at h
  | _, .element ns n as ls cs, h => by
    obtain ⟨-, he, ha, hc⟩ := wfNode_element h
    obtain ⟨hnU, hH, hF⟩ := elemOK_facts he
    have st := steps_startTag n as hnU (attrsOK_of_In ha)
    simp only [serNode, toksNode]
    by_cases hv : voidIn ns n = true
    · obtain ⟨hns, hvo⟩ := voidIn_html hv
      have hr : isRaw (lowerS n) = false := by
        rw [(hH hns).2]
        cases e : isRaw n
        · rfl
        · rw [isVoid_of_isRaw n e] at hvo; exact absurd hvo (by simp)
      simp only [hv, ite_true, List.append_nil]
      simpa [hr] using st
    · simp only [hv, ↓reduceIte, Bool.false_eq_true] at hc ⊢
      by_cases hr : rawIn ns n = true
      · obtain ⟨hns, hri⟩ := rawIn_html hr
        have hl := (hH hns).2
        simp only [hr, ↓reduceIte] at hc ⊢
        rw [hl] at st ⊢
        simp only [hri, ↓reduceIte] at st
        rw [List.append_assoc (rawText cs) ('<' :: '/' :: n) ['>']]
        rw [steps_append_of st (steps_append_of (steps_raw n _ (rawText_ok cs hc))
          (steps_rawEnd n hri))]
        simp
      · simp only [hr, ↓reduceIte, Bool.false_eq_true] at hc ⊢
        have hr' : isRaw (lowerS n) = false := by
          by_cases hns : ns = .html
          · subst hns
            rw [(hH rfl).2]
            simpa [rawIn] using hr
          · exact hF hns
        simp only [hr', Bool.false_eq_true, ↓reduceIte] at st
        rw [List.append_assoc (preLF ns n cs ++ serList cs) ('<' :: '/' :: n) ['>']]
        rw [steps_append_of st (steps_append_of (steps_append_of (steps_preLF ns n cs)
          (steps_list (childCtx ns n) cs hc)) (steps_endTag n hnU))]
        simp
theorem steps_list {L : Type} : ∀ (c : Ctx) (ts : List (DNode L)), wfList c ts = true →
    steps .data (serList ts) = (.data, toksList ts)
  | _, [], _ => rfl
  | c, t :: ts, h => by
    simp only [wfList, Bool.and_eq_true] at h
    simp only [serList, toksList]
    exact steps_append_of (steps_node c t h.1.1) (steps_list c ts h.1.2)
end

/-! ## Tree construction -/

theorem feed_nil {L : Type} (st : BSt L) : feed st [] = st := rfl

theorem feed_cons {L : Type} (st : BSt L) (t : Token) (ts : List Token) :
    feed st (t :: ts) = feed (feed1 st t) ts := rfl

theorem feed_append {L : Type} (st : BSt L) (a b : List Token) :
    feed st (a ++ b) = feed (feed st a) b := by
  simp [feed, List.foldl_append]

theorem feed1_char {L : Type} (fr : Frame L) (os : List (Frame L)) (c : Char) (hc : c ≠ '\x00') :
    feed1 (⟨fr :: os, false⟩ : BSt L) (.char c) = ⟨addChar c (fr :: os), false⟩ := by
  simp only [feed1]
  split <;> simp

theorem feed_chars_ext {L : Type} (ns : Ns) (n : Str) (as : List (Str × Str)) (os : List (Frame L))
    (ks : List (DNode L)) (t d : Str) (hd : noNul d = true) :
    feed ⟨⟨ns, n, as, .text t :: ks⟩ :: os, false⟩ (d.map .char) =
      ⟨⟨ns, n, as, .text (t ++ d) :: ks⟩ :: os, false⟩ := by
  induction d generalizing t with
  | nil => simp [feed_nil]
  | cons c d ih =>
    simp [noNul] at hd
    have hc : c ≠ '\x00' := fun h => hd.1 (h ▸ rfl)
    rw [List.map_cons, feed_cons, feed1_char _ _ _ hc]
    simp only [addChar]
    rw [ih _ (by simp [noNul]; exact hd.2)]
    simp

theorem feed_chars {L : Type} (ns : Ns) (n : Str) (as : List (Str × Str)) (os : List (Frame L))
    (ks : List (DNode L)) (d : Str) (hd : d.isEmpty = false) (hn : noNul d = true)
    (hk : headIsText ks = false) :
    feed ⟨⟨ns, n, as, ks⟩ :: os, false⟩ (d.map .char) = ⟨⟨ns, n, as, .text d :: ks⟩ :: os, false⟩ := by
  match d, hd with
  | c :: d', _ =>
    simp [noNul] at hn
    have hc : c ≠ '\x00' := fun h => hn.1 (h ▸ rfl)
    rw [List.map_cons, feed_cons, feed1_char _ _ _ hc]
    have : addChar c (⟨ns, n, as, ks⟩ :: os : List (Frame L)) =
        ⟨ns, n, as, .text [c] :: ks⟩ :: os := by
      simp only [addChar]
      match ks, hk with
      | [], _ => rfl
      | .comment _ :: _, _ => rfl
      | .element _ _ _ _ _ :: _, _ => rfl
      | .raw _ :: _, _ => rfl
    rw [this, feed_chars_ext ns n as os ks [c] d' (by simp [noNul]; exact hn.2)]
    simp

theorem feed1_skip {L : Type} (stk : List (Frame L)) (t : Token) (h : t ≠ .char '\n') :
    feed1 ⟨stk, true⟩ t = feed1 ⟨stk, false⟩ t := by
  cases t with
  | char c =>
    have : c ≠ '\n' := fun e => h (e ▸ rfl)
    cases stk with
    | nil => rfl
    | cons fr os => simp [feed1, this]
  | comment d => rfl
  | startTag n as sc => cases stk <;> rfl
  | endTag n =>
    rcases stk with _ | ⟨fr, _ | ⟨p, os⟩⟩ <;> rfl

/-- The first token of the content and end tag of an element that does not start with a line
    feed. -/
theorem toks_head {L : Type} (c : Ctx) (cs : List (DNode L)) (m : Str) (h : wfList c cs = true)
    (hl : startsWithLF cs = false) :
    ∃ t rest, toksList cs ++ [Token.endTag m] = t :: rest ∧ t ≠ .char '\n' := by
  match cs, h, hl with
  | [], _, _ => exact ⟨_, _, rfl, by simp⟩
  | .text [] :: _, h, _ => simp [wfList, wfNode] at h
  | .text (c :: d) :: cs', _, hl =>
    refine ⟨.char c, _, rfl, ?_⟩
    intro e
    simp at e
    subst e
    simp [startsWithLF] at hl
  | .comment d :: cs', _, _ => exact ⟨.comment d, _, rfl, by simp⟩
  | .element ns n as ls ks :: cs', _, _ => exact ⟨.startTag (lowerS n) as false, _, rfl, by simp⟩
  | .raw _ :: _, h, _ => simp [wfList, wfNode] at h

theorem closeUntil_top {L : Type} (ns : Ns) (m : Str) (bs : List (Str × Str)) (k : List (DNode L))
    (p : Frame L) (os : List (Frame L)) :
    closeUntil m (⟨ns, m, bs, k⟩ :: p :: os) =
      { p with kids := Frame.close ⟨ns, m, bs, k⟩ :: p.kids } :: os := by
  simp [closeUntil]

theorem feed_endTag {L : Type} (ens : Ns) (m : Str) (bs : List (Str × Str)) (k : List (DNode L))
    (ns : Ns) (n : Str) (as : List (Str × Str)) (ks : List (DNode L)) (os : List (Frame L))
    (hm : ens = .html → lowerS m = m) :
    feed1 ⟨⟨ens, m, bs, k⟩ :: ⟨ns, n, as, ks⟩ :: os, false⟩ (.endTag (lowerS m)) =
      ⟨⟨ns, n, as, .element ens m bs [] k.reverse :: ks⟩ :: os, false⟩ := by
  by_cases he : ens = .html
  · subst he
    rw [hm rfl]
    have hany : (List.dropLast (⟨.html, m, bs, k⟩ :: ⟨ns, n, as, ks⟩ :: os : List (Frame L))).any
        (fun fr => fr.name == m) = true := by
      simp [List.dropLast_cons_cons]
    simp only [feed1, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hany, closeUntil_top]
    rfl
  · simp only [feed1, ne_eq, he, not_false_eq_true, true_and, ↓reduceIte, closeTop]
    rfl

/-- Whether a line feed after the start tag of an element is ignored: after `pre` in HTML
    (markup.whitespace.pre-newline). -/
def preSkip (ns : Ns) (m : Str) : Bool :=
  match ns with
  | .html => m == preName
  | _ => false

theorem startHtml_ok {L : Type} (stk : List (Frame L)) (ens : Ns) (m : Str)
    (bs : List (Str × Str)) (he : elemOK .html ens m = true) :
    startHtml stk (lowerS m) bs =
      if voidIn ens m then ⟨addKid (.element ens m bs [] []) stk, false⟩
      else ⟨⟨ens, m, bs, []⟩ :: stk, preSkip ens m⟩ := by
  cases ens <;> simp only [elemOK, beq_iff_eq] at he
  · have hl := lowerS_of_nameOK m (nameOK_of_safeName m he)
    obtain ⟨h1, h2⟩ := safe_ne m he
    rw [hl]
    by_cases hv : isVoid m = true <;>
      simp [startHtml, h1, h2, isParserVoid_of_safe m he, voidIn, preSkip, hv]
  · subst he; rfl
  · subst he; rfl

theorem feed_start {L : Type} (ns : Ns) (n : Str) (as : List (Str × Str)) (ks : List (DNode L))
    (os : List (Frame L)) (ens : Ns) (m : Str) (bs : List (Str × Str))
    (he : elemOK (childCtx ns n) ens m = true) :
    feed1 (⟨⟨ns, n, as, ks⟩ :: os, false⟩ : BSt L) (.startTag (lowerS m) bs false) =
      if voidIn ens m then ⟨⟨ns, n, as, .element ens m bs [] [] :: ks⟩ :: os, false⟩
      else ⟨⟨ens, m, bs, []⟩ :: ⟨ns, n, as, ks⟩ :: os, preSkip ens m⟩ := by
  have hhtml : childCtx ns n = .html → htmlMode ns n = true := by
    cases ns <;> simp [childCtx, htmlMode] <;> split <;> simp_all
  by_cases hc : childCtx ns n = .html
  · rw [hc] at he
    simp only [feed1, hhtml hc, ↓reduceIte]
    rw [startHtml_ok _ ens m bs he]
    split <;> rfl
  · cases ns with
    | html => simp [childCtx] at hc
    | svg =>
      have hn : (n == foreignObjectName) = false := by
        cases e : (n == foreignObjectName)
        · rfl
        · simp [childCtx, e] at hc
      have hc' : childCtx .svg n = .svg := by simp [childCtx, hn]
      rw [hc'] at he
      cases ens <;> simp only [elemOK, List.contains_iff_mem] at he
      all_goals try (simp at he)
      obtain ⟨-, h2, h3, -⟩ := svgNames_facts m he
      simp only [feed1, htmlMode, hn, Bool.false_eq_true, ↓reduceIte, h3, h2, voidIn, preSkip]
    | mathml =>
      have hn : mathTextNames.contains n = false := by
        cases e : mathTextNames.contains n
        · rfl
        · have hct : childCtx .mathml n = .textOnly := by
            simp [childCtx, List.contains_iff_mem.mp e]
          rw [hct] at he
          cases ens <;> simp [elemOK] at he
      have hn' : n ∉ mathTextNames := by simpa using hn
      have hc' : childCtx .mathml n = .mathml := by simp [childCtx, hn']
      rw [hc'] at he
      cases ens <;> simp only [elemOK, List.contains_iff_mem] at he
      all_goals try (simp at he)
      obtain ⟨-, h2, h3, -⟩ := mathNames_facts m he
      rw [h2] at h3
      have h3' : m ∉ breakoutNames := by simpa using h3
      simp [feed1, htmlMode, hn', h3', h2, voidIn, preSkip]

mutual
theorem feed_node {L : Type} : ∀ (t : DNode L) (ns : Ns) (n : Str) (as : List (Str × Str))
    (ks : List (DNode L)) (os : List (Frame L)), wfNode (childCtx ns n) t = true →
    (t.isText = true → headIsText ks = false) →
    feed ⟨⟨ns, n, as, ks⟩ :: os, false⟩ (toksNode t) = ⟨⟨ns, n, as, t :: ks⟩ :: os, false⟩
  | .text d, ns, n, as, ks, os, h, hk => by
    simp only [wfNode, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [toksNode]
    exact feed_chars ns n as os ks d h.1 h.2 (hk rfl)
  | .comment d, ns, n, as, ks, os, _, _ => rfl
  | .raw _, _, _, _, _, _, h, _ => by simp [wfNode] at h
  | .element ens m bs ls cs, ns, n, as, ks, os, h, _ => by
    obtain ⟨hls, he, -, hc⟩ := wfNode_element h
    obtain ⟨-, hH, -⟩ := elemOK_facts he
    have hm : ens = .html → lowerS m = m := fun e => (hH e).2
    subst hls
    simp only [toksNode]
    rw [feed_cons, feed_start ns n as ks os ens m bs he]
    by_cases hv : voidIn ens m = true
    · simp only [hv, ite_true] at hc ⊢
      have : cs = [] := by simpa using hc
      subst this
      rfl
    · simp only [hv, ↓reduceIte, Bool.false_eq_true] at hc ⊢
      by_cases hr : rawIn ens m = true
      · obtain ⟨hens, -⟩ := rawIn_html hr
        subst hens
        simp only [hr, ite_true] at hc ⊢
        have hpre : preSkip .html m = false := by
          cases e : preSkip .html m
          · rfl
          · simp [preSkip] at e; subst e; simp [rawIn, isRaw_pre] at hr
        rw [hpre, feed_append]
        match cs, hc with
        | [], _ => simp [rawText, feed_nil, feed_cons, feed_endTag _ _ _ _ _ _ _ _ _ hm]
        | [.text d], hc =>
          simp only [rawKids, rawOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hnul : noNul d = true := by
            have := hc.2
            simp only [noNul, Bool.not_eq_true']
            cases e : d.contains '\x00'
            · rfl
            · exfalso
              obtain ⟨x, hx, hx2⟩ : ∃ x ∈ d, x = '\x00' := by
                simpa using e
              have := List.all_eq_true.mp this x hx
              simp [rawCharOK, hx2] at this
          have : rawText ([DNode.text d] : List (DNode L)) = d := by simp [rawText]
          rw [this, feed_chars .html m bs (⟨ns, n, as, ks⟩ :: os) [] d hc.1 hnul rfl]
          simp [feed_cons, feed_nil, feed_endTag _ _ _ _ _ _ _ _ _ hm]
      · simp only [hr, ite_false, Bool.false_eq_true] at hc ⊢
        unfold preLF
        by_cases hp : ens = .html ∧ m = preName ∧ startsWithLF cs = true
        · obtain ⟨rfl, rfl, hl⟩ := hp
          simp only [hl, and_self, ↓reduceIte]
          have hm' : preSkip .html preName = true := rfl
          rw [hm', List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
            List.nil_append, feed_cons]
          have : feed1 (⟨⟨.html, preName, bs, []⟩ :: ⟨ns, n, as, ks⟩ :: os, true⟩ : BSt L)
              (.char '\n') = ⟨⟨.html, preName, bs, []⟩ :: ⟨ns, n, as, ks⟩ :: os, false⟩ := by
            simp [feed1, htmlMode]
          rw [this, feed_append, feed_list cs .html preName bs [] _ hc (fun _ => rfl)]
          simp [feed_cons, feed_nil, feed_endTag _ _ _ _ _ _ _ _ _ hm]
        · simp only [hp, ↓reduceIte, List.map_nil, List.nil_append]
          have key : feed (⟨⟨ens, m, bs, []⟩ :: ⟨ns, n, as, ks⟩ :: os, preSkip ens m⟩ : BSt L)
              (toksList cs ++ [Token.endTag (lowerS m)]) =
              feed ⟨⟨ens, m, bs, []⟩ :: ⟨ns, n, as, ks⟩ :: os, false⟩
                (toksList cs ++ [Token.endTag (lowerS m)]) := by
            cases e : preSkip ens m
            · rfl
            · have hpm : ens = .html ∧ m = preName := by
                cases ens <;> simp_all [preSkip]
              have hl : startsWithLF cs = false := by
                cases e2 : startsWithLF cs
                · rfl
                · exact absurd ⟨hpm.1, hpm.2, e2⟩ hp
              obtain ⟨tk, rest, he', hne⟩ := toks_head (childCtx ens m) cs (lowerS m) hc hl
              rw [he', feed_cons, feed_cons, feed1_skip _ _ hne]
          rw [key, feed_append, feed_list cs ens m bs [] _ hc (fun _ => rfl)]
          simp [feed_cons, feed_nil, feed_endTag _ _ _ _ _ _ _ _ _ hm]
theorem feed_list {L : Type} : ∀ (ts : List (DNode L)) (ns : Ns) (n : Str)
    (as : List (Str × Str)) (ks : List (DNode L)) (os : List (Frame L)),
    wfList (childCtx ns n) ts = true →
    (headIsText ts = true → headIsText ks = false) →
    feed ⟨⟨ns, n, as, ks⟩ :: os, false⟩ (toksList ts) = ⟨⟨ns, n, as, ts.reverse ++ ks⟩ :: os, false⟩
  | [], _, _, _, _, _, _, _ => rfl
  | t :: ts, ns, n, as, ks, os, h, hk => by
    simp only [wfList, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [toksList]
    rw [feed_append, feed_node t ns n as ks os h.1.1 hk,
      feed_list ts ns n as (t :: ks) os h.1.2 (fun ht => by
        simp only [headIsText]
        cases e : t.isText
        · rfl
        · simp [e, ht] at h)]
    simp
end

/-! ## No carriage return in a serialization -/

theorem cr_not_mem_escTextC (c : Char) : '\r' ∉ escTextC c := by
  unfold escTextC
  split
  · decide
  · split
    · decide
    · split
      · decide
      · rename_i h; simp; exact fun e => h e.symm

theorem cr_not_mem_escAttrC (c : Char) : '\r' ∉ escAttrC c := by
  unfold escAttrC
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · rename_i h; simp; exact fun e => h e.symm

theorem cr_not_mem_escText (d : Str) : '\r' ∉ escText d := by
  simp only [escText, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => cr_not_mem_escTextC c

theorem cr_not_mem_escAttr (d : Str) : '\r' ∉ escAttr d := by
  simp only [escAttr, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => cr_not_mem_escAttrC c

theorem cr_not_mem_attrName (k : Str) (h : attrNameOK k = true) : '\r' ∉ k := by
  intro hm
  match k, h with
  | c :: k', h =>
    simp only [attrNameOK, Bool.and_eq_true, List.all_eq_true] at h
    exact (attrChar_facts '\r' (h.2 _ hm)).2.2.2.2.2.1 rfl

theorem cr_not_mem_name (n : Str) (h : nameOKU n = true) : '\r' ∉ n := by
  intro hm
  match n, h with
  | c :: n', h =>
    simp only [nameOKU, Bool.and_eq_true, List.all_eq_true] at h
    exact (nameCharU_facts '\r' (h.2 _ hm)).2.2.2.2 rfl

theorem cr_not_mem_serAttrs (as : List (Str × Str)) (h : attrsOK as = true) :
    '\r' ∉ serAttrs as := by
  simp only [attrsOK, Bool.and_eq_true, List.all_eq_true] at h
  simp only [serAttrs, serAttr, List.mem_flatMap, not_exists, not_and]
  intro a ha hm
  have hk := cr_not_mem_attrName a.1 (h.1 a ha).1
  simp [hk, cr_not_mem_escAttr] at hm

theorem cr_not_mem_rawText {L : Type} (cs : List (DNode L)) (h : rawKids cs = true) :
    '\r' ∉ rawText cs := by
  intro hm
  have := List.all_eq_true.mp (rawText_ok cs h) _ hm
  simp [rawCharOK] at this

theorem cr_not_mem_preLF {L : Type} (ns : Ns) (n : Str) (cs : List (DNode L)) :
    '\r' ∉ preLF ns n cs := by
  unfold preLF; split <;> decide

mutual
theorem cr_not_mem_serNode {L : Type} : ∀ (c : Ctx) (t : DNode L), wfNode c t = true →
    '\r' ∉ serNode t
  | _, .text d, _ => by simp only [serNode]; exact cr_not_mem_escText d
  | _, .comment d, h => by
    simp only [serNode]
    simp only [wfNode, commentOK, List.all_eq_true] at h
    intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hm
    rcases hm with (hm | hm) | hm
    · simp at hm
    · have := h _ hm; simp [commentCharOK] at this
    · simp at hm
  | _, .raw _, h => by simp [wfNode] at h
  | _, .element ns n as ls cs, h => by
    obtain ⟨-, he, ha, hc⟩ := wfNode_element h
    have hn := cr_not_mem_name n (elemOK_facts he).1
    have hat := cr_not_mem_serAttrs as (attrsOK_of_In ha)
    simp only [serNode]
    intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hm
    split at hm
    · simp_all
    · rename_i hv
      simp only [hv] at hc
      split at hm
      · rename_i hr
        simp only [hr, ite_true] at hc
        have := cr_not_mem_rawText cs hc
        simp_all
      · rename_i hr
        simp only [hr, ite_false, Bool.false_eq_true] at hc
        have h1 := cr_not_mem_serList _ cs hc
        have h2 := cr_not_mem_preLF ns n cs
        simp_all
theorem cr_not_mem_serList {L : Type} : ∀ (c : Ctx) (ts : List (DNode L)), wfList c ts = true →
    '\r' ∉ serList ts
  | _, [], _ => by simp [serList]
  | c, t :: ts, h => by
    simp only [wfList, Bool.and_eq_true] at h
    simp only [serList, List.mem_append, not_or]
    exact ⟨cr_not_mem_serNode c t h.1.1, cr_not_mem_serList c ts h.1.2⟩
end

theorem normNL_id (s : Str) (h : '\r' ∉ s) : normNL s = s := by
  induction s with
  | nil => simp [normNL]
  | cons c s ih =>
    have hc : c ≠ '\r' := fun e => h (e ▸ List.mem_cons_self)
    have hs : '\r' ∉ s := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [normNL]
    simp [hc, ih hs]

/-! ## The round trip -/

/-- **Round trip** (sec-annex-d-ssr-theorems, text.server.escape, attr.server.escape,
    markup.element.server, markup.element.server-raw, ns.server-case): parsing the HTML
    serialization of a serializable list of nodes, as HTML content, yields the same nodes, with
    their namespaces. -/
theorem parse_serialize {L : Type} (ns : List (DNode L)) (h : wfList .html ns = true) :
    parseHtml (serList ns) = ns := by
  unfold parseHtml run
  rw [normNL_id _ (cr_not_mem_serList .html ns h), steps_list .html ns h]
  simp only [eof, List.append_nil]
  rw [feed_list ns .html [] [] [] [] h (fun _ => rfl)]
  simp [closeAll]

/-- **Escaping safety of text** (text.server.escape, markup.expression-tag.no-html): the
    serialization of any text is read as character tokens, one for each of its code points, so
    it cannot start a tag, an end tag or a comment. -/
theorem tokens_escText (d : Str) : run .data (escText d) = d.map .char := by
  simp [run, steps_data_escText, eof]

/-- **Escaping safety of attribute values** (attr.server.escape, attr.server.serialize): a start
    tag with attributes of valid, distinct names and any values without U+0000 is read as one
    start tag token with exactly those attributes, in order: no value can end the tag, end its
    own value, or add or remove an attribute. -/
theorem tokens_startTag (n : Str) (as : List (Str × Str)) (hn : nameOK n = true)
    (ha : attrsOK as = true) (hr : isRaw n = false) :
    run .data ('<' :: n ++ serAttrs as ++ ['>']) = [.startTag n as false] := by
  unfold run
  rw [steps_startTag n as (nameOKU_of_nameOK n hn) ha, lowerS_of_nameOK n hn]
  simp [hr, eof]

/-- **Escaping safety in a document** (text.server.escape, attr.server.escape): an element whose
    attribute values and text content are arbitrary (without U+0000) is parsed back as that
    element with exactly those attributes and that one text child. -/
theorem parse_element_text {L : Type} (n : Str) (as : List (Str × Str)) (d : Str)
    (hn : safeName n = true) (hv : isVoid n = false) (hr : isRaw n = false)
    (ha : attrsOK as = true) (hd : d ≠ []) (hnul : noNul d = true) :
    parseHtml (L := L) (serList [DNode.element .html n as ([] : List L) [.text d]]) =
      [DNode.element .html n as ([] : List L) [.text d]] := by
  apply parse_serialize
  cases d with
  | nil => exact absurd rfl hd
  | cons c d' =>
    simp [wfList, wfNode, elemOK, hn, attrsOKIn, ha, nsAttrOK, voidIn, rawIn, hv, hr, hnul,
      headIsText, DNode.isText]

end SvelteSSR
