/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the server output of a node.

  * `output_split`: the output of a fragment is the output of its nodes, in order;
  * `text_server` (markup.expression-tag.server), `element_server`, `noscript_server` (markup.element.server),
    `raw_server`, `raw_server_foreign` (markup.element.server-raw), `ns_case`, `ns_case_spread` (ns.server-case).
-/
import SvelteSSR.Pkg02Markup15Attrs
import SvelteSSR.RoundTrip

namespace SvelteSSR.Pkg02Markup15

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.Pkg02Markup09 (isEvent)
open SvelteSSR.Pkg19CustomElements08 (spreadName lastValue)

set_option autoImplicit false

variable {V : Type}

theorem out_append (a b : List (DNode Unit)) : out (a ++ b) = out a ++ out b := by
  induction a with
  | nil => simp [out]
  | cons x a ih => simp [out, ih]

/-- The output of a fragment is the output of its nodes in order, whatever is around a node. -/
theorem output_split {S : MCtx V} {M : Markers} {sc : Scope V} {post : List Nd} {n : Nd} :
    ∀ {pre : List Nd} {ds : List (DNode Unit)}, sL S M sc (pre ++ n :: post) = .ok ds →
      ∃ a b c, sL S M sc pre = .ok a ∧ sN S M sc n = .ok b ∧ sL S M sc post = .ok c ∧
        out ds = out a ++ out b ++ out c
  | [], ds, h => by
    simp only [List.nil_append, sL] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨[], b, c, by simp [sL]; rfl, hb, hc, by simp [out, out_append]⟩
  | x :: pre, ds, h => by
    simp only [List.cons_append, sL] at h
    obtain ⟨x', hx, h⟩ := E.bind_ok h
    obtain ⟨r, hr, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := output_split hr
    refine ⟨x' ++ a, b, c, ?_, h2, h3, by simp [out_append, h4]⟩
    simp only [sL, hx, h1]; rfl

/-- **Text runs** (markup.expression-tag.server): the output of a text run, wherever it is, is the escaped text of
    EvaluateTextRun, each expression converted with ToString. A `{@html}` tag, by contrast, is written as it is. -/
theorem text_server {S : MCtx V} {M : Markers} {sc : Scope V} {pre post : List Nd} {ps : List TPart}
    {ds : List (DNode Unit)} (h : sL S M sc (pre ++ .text ps :: post) = .ok ds) :
    ∃ s a c, textRun S.srv sc ps = .ok s ∧ sL S M sc pre = .ok a ∧ sL S M sc post = .ok c ∧
      out ds = out a ++ escText s.toList ++ out c := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := output_split h
  simp only [sN] at h2
  obtain ⟨s, hs, h2⟩ := E.bind_ok h2
  cases E.pure_ok h2
  refine ⟨s, a, c, hs, h1, h3, ?_⟩
  rw [h4]
  split
  · rename_i e; subst e; rfl
  · simp [out, out1]

/-- The content of an element in the output: verbatim in a raw text element in the HTML namespace. -/
def inner (ns : Ns) (name : Str) (ks : List (DNode Unit)) : Str := if isHtml ns && isRaw name then rawText ks else out ks

/-- **Elements** (markup.element.server): the output of a regular element is `<`, its name (in lower case in the HTML
    namespace), its attributes (`tagAttrs`, of `serialize` and `spread_text`), `>`, and, unless it is void, its content
    and its end tag. The content is the output of its child nodes; that of a `textarea` with a `value` that is neither
    undefined nor null is this value (html.textarea.server). -/
theorem element_server {S : MCtx V} {M : Markers} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {kids : List Nd} {ds : List (DNode Unit)} (h : sN S M sc (.el pos ns tag items kids) = .ok ds) :
    ∃ as ks, tagAttrs S ns tag items sc = .ok as ∧
      out ds = '<' :: (tagName ns tag).toList ++ txt as ++ ['>'] ++
        (if isVoid (tagName ns tag).toList then [] else
          inner ns (tagName ns tag).toList ks ++ '<' :: '/' :: (tagName ns tag).toList ++ ['>']) ∧
      (sL S M sc kids = .ok ks ∨ (isTag "textarea" ns tag = true ∧ ∃ s, areaText S ns items sc = .ok (some s) ∧
        ks = if s = "" then [] else [.text s.toList])) := by
  have form : ∀ as ks, out [DNode.element ns (tagName ns tag).toList (toD as) ([] : List Unit) ks] =
      '<' :: (tagName ns tag).toList ++ txt as ++ ['>'] ++
        (if isVoid (tagName ns tag).toList then [] else
          inner ns (tagName ns tag).toList ks ++ '<' :: '/' :: (tagName ns tag).toList ++ ['>']) := by
    intro as ks; simp [out, out1, txt, inner]
  simp only [sN] at h
  obtain ⟨as, ha, h⟩ := E.bind_ok h
  have ha := nodeAttrs_ok ha
  split at h
  · rename_i hta
    obtain ⟨t, ht, h⟩ := E.bind_ok h
    split at h
    · rename_i s
      cases E.pure_ok h
      exact ⟨as, _, ha, form _ _, .inr ⟨hta, s, ht, rfl⟩⟩
    · obtain ⟨ks, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact ⟨as, ks, ha, form _ _, .inl hk⟩
  · obtain ⟨ks, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨as, ks, ha, form _ _, .inl hk⟩

theorem isTag_name {n : String} {ns : Ns} {tag : String} (h : isTag n ns tag = true) :
    isHtml ns = true ∧ tagName ns tag = n := by
  simpa [isTag] using h

theorem isTag_ne {n m : String} {ns : Ns} {tag : String} (h : isTag n ns tag = true) (e : n ≠ m) :
    isTag m ns tag = false := by
  have := isTag_name h
  simp [isTag, this.1, this.2, e]

/-- **`noscript`** (markup.element.server): in any spelling, with its attributes and its content. -/
theorem noscript_server {S : MCtx V} {M : Markers} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {kids : List Nd} {ds : List (DNode Unit)} (hn : isTag "noscript" ns tag = true)
    (h : sN S M sc (.el pos ns tag items kids) = .ok ds) :
    ∃ as ks, tagAttrs S ns tag items sc = .ok as ∧ sL S M sc kids = .ok ks ∧
      out ds = "<noscript".toList ++ txt as ++ ['>'] ++ out ks ++ "</noscript>".toList := by
  obtain ⟨as, ks, h1, h2, h3⟩ := element_server h
  obtain ⟨hns, ht⟩ := isTag_name hn
  have hns : ns = .html := by cases ns <;> first | rfl | cases hns
  subst hns
  refine ⟨as, ks, h1, ?_, ?_⟩
  · rcases h3 with h3 | ⟨h3, _⟩
    · exact h3
    · rw [isTag_ne hn (by decide)] at h3; cases h3
  · have v1 : isVoid "noscript".toList = false := by decide
    have v2 : isRaw "noscript".toList = false := by decide
    rw [h2, ht]
    simp only [inner, v1, v2]
    simp

/-- A `script` or `style` element of a template with the raw text `s`. -/
theorem raw_element {S : MCtx V} {M : Markers} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {s : String} {ds : List (DNode Unit)} (hr : isRaw tag.toList = true)
    (h : sN S M sc (.el pos ns tag items [.text [.text s]]) = .ok ds) :
    ∃ as, tagAttrs S ns tag items sc = .ok as ∧
      out ds = '<' :: tag.toList ++ txt as ++ ['>'] ++ (if isHtml ns then s.toList else escText s.toList) ++
        '<' :: '/' :: tag.toList ++ ['>'] := by
  obtain ⟨as, ks, h1, h2, h3⟩ := element_server h
  have hlow : ∀ x ∈ rawNames, x.map Char.toLower = x := by decide
  have hn : tagName ns tag = tag := by
    unfold tagName; split
    · apply String.toList_injective
      rw [Pkg02Markup09.lower_list, hlow _ (List.contains_iff_mem.mp hr)]
    · rfl
  have facts : ∀ x ∈ rawNames, x ≠ "textarea".toList ∧ isVoid x = false := by decide
  have hf := facts _ (List.contains_iff_mem.mp hr)
  have hks : sL S M sc [.text [.text s]] = .ok ks := by
    rcases h3 with h3 | ⟨h3, _⟩
    · exact h3
    · obtain ⟨_, h3⟩ := isTag_name h3
      rw [hn] at h3
      exact absurd (congrArg String.toList h3) hf.1
  obtain ⟨u, hu, hks'⟩ : ∃ u, textRun S.srv sc [.text s] = .ok u ∧
      ks = (if u = "" then [] else [DNode.text u.toList]) := by
    simp only [sL, sN] at hks
    obtain ⟨b, hb, hks⟩ := E.bind_ok hks
    obtain ⟨u, hu, hb⟩ := E.bind_ok hb
    cases E.pure_ok hb
    cases E.pure_ok hks
    exact ⟨u, hu, by simp⟩
  have hu' : u = s := by
    have : textRun S.srv sc [.text s] = .ok s := by simp [textRun]; rfl
    rw [this] at hu; cases hu; rfl
  subst hu'
  refine ⟨as, h1, ?_⟩
  have v : isVoid tag.toList = false := hf.2
  rw [h2, hn, v, hks']
  simp only [inner, hr, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  cases isHtml ns <;> by_cases e : u = "" <;> simp [e, rawText, out, out1, escText]

/-- **Nested raw text elements** (markup.element.server-raw): the content of a `script` or `style` element in the HTML
    namespace is its raw text; it is written between the start tag and the end tag without any change. -/
theorem raw_server {S : MCtx V} {M : Markers} {sc : Scope V} {pos : Nat} {tag : String} {items : List It}
    {s : String} {ds : List (DNode Unit)} (hr : isRaw tag.toList = true)
    (h : sN S M sc (.el pos .html tag items [.text [.text s]]) = .ok ds) :
    ∃ as, tagAttrs S .html tag items sc = .ok as ∧
      out ds = '<' :: tag.toList ++ txt as ++ ['>'] ++ s.toList ++ '<' :: '/' :: tag.toList ++ ['>'] :=
  raw_element hr h

/-- The same in the SVG and MathML namespaces (markup.element.server-raw): the raw text is written with `&` and `<` escaped,
    and the tokenizer of the HTML parser, which reads it as ordinary text there, gives the characters of the raw text back. -/
theorem raw_server_foreign {S : MCtx V} {M : Markers} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {items : List It}
    {s : String} {ds : List (DNode Unit)} (hns : isHtml ns = false) (hr : isRaw tag.toList = true)
    (h : sN S M sc (.el pos ns tag items [.text [.text s]]) = .ok ds) :
    ∃ as, tagAttrs S ns tag items sc = .ok as ∧
      out ds = '<' :: tag.toList ++ txt as ++ ['>'] ++ escText s.toList ++ '<' :: '/' :: tag.toList ++ ['>'] ∧
      run .data (escText s.toList) = s.toList.map .char := by
  obtain ⟨as, h1, h2⟩ := raw_element hr h
  rw [hns] at h2
  exact ⟨as, h1, h2, tokens_escText _⟩

/-! ## The case of names -/

/-- ASCII lowercase of one code point: only `A` to `Z` change. -/
def low (c : Char) : Char := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

/-- A name in the server output (ns.server-case): in ASCII lower case in the HTML namespace, and as written in the SVG
    and MathML namespaces. -/
def cased (ns : Ns) (n : String) : Str :=
  match ns with
  | .html => n.toList.map low
  | _ => n.toList

theorem low_eq (c : Char) : c.toLower = low c := by
  have h := Pkg02Markup09.char_lower_toNat c
  unfold low
  split
  · rename_i hc
    rw [ite_eq_left hc] at h
    rw [← h, Char.ofNat_toNat]
  · rename_i hc
    rw [ite_eq_right hc] at h
    rw [← Char.ofNat_toNat c.toLower, h, Char.ofNat_toNat]

theorem lower_low (s : String) : s.toLower.toList = s.toList.map low := by
  rw [Pkg02Markup09.lower_list]; exact List.map_congr_left fun c _ => low_eq c

theorem tagName_cased (ns : Ns) (tag : String) : (tagName ns tag).toList = cased ns tag := by
  cases ns <;> simp [tagName, isHtml, cased, lower_low]

theorem srvName_cased (ns : Ns) (n : String) : (srvName ns n).toList = cased ns n := by
  cases ns <;> simp [srvName, isHtml, cased, lower_low]

theorem ser_name {S : MCtx V} {name : String} {v : V} {b : Bool} {o : Str} (h : SerializeAttribute S name v b o) :
    o = [] ∨ ∃ val, o = ' ' :: name.toList ++ ['=', '"'] ++ esc val ++ ['"'] := by
  cases h with
  | nullish => exact .inl rfl
  | falsy => exact .inl rfl
  | present => exact .inr ⟨[], by simp [esc]⟩
  | text => exact .inr ⟨_, rfl⟩

/-- **The case of tag names and attribute names** (ns.server-case): the output of an element starts with its tag name
    `cased` by its namespace and, unless it is void, ends with the end tag of this name; every attribute of a start tag
    without a spread attribute (other than the event attributes, defaults and `textarea` values, which have clauses of
    their own) is omitted or written under its name `cased` by the classification of the element (`caseNs`). -/
theorem ns_case {S : MCtx V} {M : Markers} {sc : Scope V} {pos : Nat} {ns : Ns} {tag : String} {pre post : List It}
    {n : String} {v : AVal} {kids : List Nd} {ds : List (DNode Unit)}
    (hs : (pre ++ .attr n v :: post).any It.isSpread = false) (he : isEvent n v = false) (hd : dflt n = none)
    (hc : isContent ns tag (srvName (caseNs ns tag) n) = false)
    (h : sN S M sc (.el pos ns tag (pre ++ .attr n v :: post) kids) = .ok ds) :
    ∃ a o b rest, out ds = '<' :: cased ns tag ++ a ++ o ++ b ++ '>' :: rest ∧
      (o = [] ∨ ∃ val, o = ' ' :: cased (caseNs ns tag) n ++ ['=', '"'] ++ esc val ++ ['"']) ∧
      (isVoid (cased ns tag) = false → ∃ c, rest = c ++ '<' :: '/' :: cased ns tag ++ ['>']) := by
  obtain ⟨as, ks, h1, h2, _⟩ := element_server h
  obtain ⟨pa, o, pb, h3, h4⟩ : ∃ (pa : List Str) (o : Str) (pb : List Str), txt as = pa.flatten ++ o ++ pb.flatten ∧
      (o = [] ∨ ∃ val, o = ' ' :: (srvName (caseNs ns tag) n).toList ++ ['=', '"'] ++ esc val ++ ['"']) := by
    cases hv : staticText v with
    | none =>
      obtain ⟨pa, o, pb, w, h3, _, h4, _, _⟩ := serialize hs h1 (dyn_of_none hv) he hd hc
      exact ⟨pa, o, pb, h3, ser_name h4⟩
    | some s =>
      obtain ⟨pa, pb, h3, _, _⟩ := serialize_static hs h1 hv he hd hc
      exact ⟨pa, _, pb, h3, .inr ⟨_, rfl⟩⟩
  rw [tagName_cased] at h2
  refine ⟨pa.flatten, o, pb.flatten, if isVoid (cased ns tag) then [] else
    inner ns (cased ns tag) ks ++ '<' :: '/' :: cased ns tag ++ ['>'], by rw [h2, h3]; simp, ?_, ?_⟩
  · rwa [srvName_cased] at h4
  · intro hv; rw [hv]; exact ⟨inner ns (cased ns tag) ks, by simp⟩

/-- The same for the properties of a merged object (ns.server-case): their names are `cased`, except on a custom element,
    where they keep their case (ce.data.server-spread-case). -/
theorem ns_case_spread {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {sc : Scope V}
    {as : List (String × String)} (hs : items.any It.isSpread = true) (h : tagAttrs S ns tag items sc = .ok as)
    (hi : isTag "input" ns tag = false) (hce : custom ns tag items = false) :
    ∃ es, mapR (entries S (caseNs ns tag) sc) items = .ok es ∧ ∀ x ∈ as, ∃ k v, lastValue k es.flatten = some v ∧
      x.1.toList = cased (caseNs ns tag) k := by
  obtain ⟨es, he, h⟩ := spread_keys hs h
  refine ⟨es, he, fun x hx => ?_⟩
  obtain ⟨k, v, h1, _, _, h2⟩ := h x hx
  refine ⟨k, v, h1, ?_⟩
  rcases h2 with h2 | ⟨h2, _⟩
  · rw [h2, hce]; cases caseNs ns tag <;> simp [spreadName, isHtml, cased, lower_low]
  · rw [hi] at h2; cases h2

end SvelteSSR.Pkg02Markup15
