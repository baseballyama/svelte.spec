/-
  Annex D.6 (SvelteRender), package 02-markup-13: elements outside foreign content (sec-namespace-foreign-breakout), in the
  layout that the HTML parser gives them.

  The program creates every element where the template has it (`creates`). An implementation may also create the DOM of a
  template, or of server output, with the HTML parser. `parseL` reads the elements of a DOM as the rules of the HTML parser
  for foreign content do: the elements of case 3 close the open SVG and MathML elements, so that they and all nodes after
  them end up outside; the elements of cases 1 and 2 are HTML elements in their place. Everything else of the parser
  (implied end tags, tables, void elements, attributes) is left out.

  * `orderL_parse`: the parser layout has the same elements, with the same data, and the same texts, in the same order.
  * `outside_html`: an element outside foreign content is an HTML element there, with its content.
  * `inside_stays`: every other child of an SVG or MathML element stays in it with its namespace, as long as no node before
    it closed the element. The one exception is `svg` in `annotation-xml`, an SVG element (sec-elementnamespace step 2).

  Clause references: sec-namespace-foreign-breakout.
-/
import SvelteRender.Pkg02Markup13Dom
import SvelteRender.Pkg02Markup09Route

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup08 (localName)
open SvelteRender.Pkg02Markup09 (lower_idem)

variable {V : Type}

/-- The tag names of case 3 (sec-namespace-foreign-breakout), without `font`. -/
def breakNames : List String :=
  ["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em", "embed", "h1", "h2", "h3",
   "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s",
   "small", "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"]

/-- The attributes that make a `font` element one of case 3 (sec-namespace-foreign-breakout). -/
def fontNames : List String := ["color", "face", "size"]

/-- The MathML text integration points of case 2 (sec-namespace-foreign-breakout). -/
def textPoints : List String := ["mi", "mo", "mn", "ms", "mtext"]

/-- The values of `encoding` of case 1 (sec-namespace-foreign-breakout). -/
def isHtmlEncoding (v : String) : Bool := v.toLower == "text/html" || v.toLower == "application/xhtml+xml"

/-- The start tag of an element closes the open SVG and MathML elements (sec-namespace-foreign-breakout case 3). -/
def breaks (name : String) (d : EData V) : Bool :=
  breakNames.contains name.toLower || (name.toLower == "font" && d.attrs.any fun p => fontNames.contains p.1)

/-- The place where the parser is (sec-namespace-foreign-breakout): in HTML content, which is also the content of an HTML
    integration point; in a MathML text integration point; or in SVG content, MathML content or the content of an
    `annotation-xml` element that is no integration point, inside HTML content (`false`) or a text integration point
    (`true`). -/
inductive Cx where
  | html | text | svg (t : Bool) | mathml (t : Bool) | anno (t : Bool)

/-- The place after the open SVG and MathML elements are closed (sec-namespace-foreign-breakout case 3). -/
def Cx.stop : Cx → Cx
  | .html => .html
  | .text => .text
  | .svg t | .mathml t | .anno t => if t then .text else .html

/-- The namespace of a place in foreign content (sec-namespace-foreign-breakout). -/
def Cx.ns : Cx → Option Ns
  | .html | .text => none
  | .svg _ => some .svg
  | .mathml _ | .anno _ => some .mathml

/-- The place inside a MathML element (sec-namespace-foreign-breakout cases 1 and 2). -/
def mathContent (t : Bool) (name : String) (d : EData V) : Cx :=
  if textPoints.contains name.toLower then .text
  else if name.toLower == "annotation-xml" then
    if d.attrs.any (fun p => p.1 == "encoding" && isHtmlEncoding p.2) then .html else .anno t
  else .mathml t

/-- What the parser does with an element at a place (sec-namespace-foreign-breakout): `none` when it closes the open
    foreign elements first, else the namespace of the element and the place inside it. -/
def enter (c : Cx) (name : String) (d : EData V) : Option (Ns × Cx) :=
  let l := name.toLower
  let own (t : Bool) : Option (Ns × Cx) :=
    if l == "svg" then some (.svg, .svg t) else if l == "math" then some (.mathml, .mathml t) else some (.html, .html)
  match c with
  | .html => own false
  | .text => if l == "mglyph" || l == "malignmark" then some (.mathml, .mathml true) else own true
  | .svg t => if breaks name d then none
    else some (.svg, if l == "desc" || l == "title" || l == "foreignobject" then .html else .svg t)
  | .mathml t => if breaks name d then none else some (.mathml, mathContent t name d)
  | .anno t => if l == "svg" then some (.svg, .svg t)
    else if breaks name d then none else some (.mathml, mathContent t name d)

mutual
/-- The nodes that stay at the place, and those that are after the closed elements, if some element closed them
    (sec-namespace-foreign-breakout). -/
def parseN (c : Cx) : Tree V → List (Tree V) × Option (List (Tree V))
  | .elem _ name d kids =>
    match enter c name d with
    | none => ([], some [.elem .html name.toLower d (parseL .html kids).1])
    | some (n, c') =>
      let r := parseL c' kids
      let e := Tree.elem n (localName name n) d r.1
      match c.ns with
      | none => (e :: r.2.getD [], none)
      | some _ => ([e], r.2)
  | t => ([t], none)

/-- `parseN` for a list of nodes: after a closed element the parser is at the place outside
    (sec-namespace-foreign-breakout). -/
def parseL (c : Cx) : List (Tree V) → List (Tree V) × Option (List (Tree V))
  | [] => ([], none)
  | t :: ts =>
    let r := parseN c t
    match r.2 with
    | none => let s := parseL c ts; (r.1 ++ s.1, s.2)
    | some o => (r.1, some (o ++ (parseL c.stop ts).1))
end

/-- All nodes that the parser makes, in document order (sec-namespace-foreign-breakout). -/
def flat (r : List (Tree V) × Option (List (Tree V))) : List (Tree V) := r.1 ++ r.2.getD []

/-- An entry of the listing of a DOM in document order (foreign-breakout.render): the data of a text, the markup of an HTML
    tag, or the lowercase name and the data of an element. -/
inductive Item (V : Type) where
  | text (s : String)
  | raw (s : String)
  | elem (name : String) (d : EData V)

mutual
/-- The nodes of a DOM in document order (ns.foreign-breakout.render). -/
def orderN : Tree V → List (Item V)
  | .text s => [.text s]
  | .raw s => [.raw s]
  | .elem _ name d kids => .elem name.toLower d :: orderL kids

/-- `orderN` for a list of nodes (ns.foreign-breakout.render). -/
def orderL : List (Tree V) → List (Item V)
  | [] => []
  | t :: ts => orderN t ++ orderL ts
end

theorem orderL_append : ∀ a b : List (Tree V), orderL (a ++ b) = orderL a ++ orderL b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, orderL, orderL_append a b, List.append_assoc]

theorem lower_local (name : String) (n : Ns) : (localName name n).toLower = name.toLower := by
  unfold localName; split
  · exact lower_idem name
  · rfl

theorem stop_ns (c : Cx) : c.stop.ns = none := by cases c <;> (try rename_i t; cases t) <;> rfl

theorem enter_none {c : Cx} (h : c.ns = none) (name : String) (d : EData V) : ∃ r, enter c name d = some r := by
  cases c with
  | html => simp only [enter]; split <;> (try split) <;> exact ⟨_, rfl⟩
  | text => simp only [enter]; repeat (first | exact ⟨_, rfl⟩ | split)
  | _ => cases h

theorem parseN_stop {c : Cx} (h : c.ns = none) (t : Tree V) : (parseN c t).2 = none := by
  cases t with
  | elem ns name d kids =>
    obtain ⟨⟨n, c'⟩, h1⟩ := enter_none h name d
    simp only [parseN, h1, h]
  | _ => rfl

/-- In HTML content nothing is moved out (sec-namespace-foreign-breakout). -/
theorem parseL_stop {c : Cx} (h : c.ns = none) : ∀ ts : List (Tree V), (parseL c ts).2 = none
  | [] => rfl
  | t :: ts => by simp only [parseL, parseN_stop h t]; exact parseL_stop h ts

mutual
theorem orderN_parse (c : Cx) : ∀ t : Tree V, orderL (flat (parseN c t)) = orderN t
  | .text s => by simp [parseN, flat, orderL, orderN]
  | .raw s => by simp [parseN, flat, orderL, orderN]
  | .elem ns name d kids => by
    simp only [parseN]
    split
    · have h := orderL_parse .html kids
      rw [flat, parseL_stop rfl, Option.getD_none, List.append_nil] at h
      simp [flat, orderL, orderN, lower_idem, h]
    · rename_i n c' _
      have h := orderL_parse c' kids
      rw [flat, orderL_append] at h
      split <;>
        simp only [flat, orderL, orderN, lower_local, List.cons_append, List.nil_append, List.append_nil,
          Option.getD_none, h]

/-- **The parser layout keeps the order** (ns.foreign-breakout.render): it has the same texts and the same elements, with
    the same names and data, in the same document order, wherever the DOM is read. -/
theorem orderL_parse (c : Cx) : ∀ ts : List (Tree V), orderL (flat (parseL c ts)) = orderL ts
  | [] => rfl
  | t :: ts => by
    have h1 := orderN_parse c t
    simp only [parseL]
    split
    · rename_i h
      have h2 := orderL_parse c ts
      simp only [flat, h, Option.getD_none, List.append_nil] at h1
      simp only [flat, orderL_append] at h2
      simp only [flat, orderL_append, List.append_assoc, h1, h2, orderL]
    · rename_i o h
      have h2 := orderL_parse c.stop ts
      simp only [flat, h, Option.getD_some, orderL_append] at h1
      rw [flat, parseL_stop (stop_ns c), Option.getD_none, List.append_nil] at h2
      simp only [flat, Option.getD_some, orderL_append, orderL, ← List.append_assoc, h1, h2]
end

/-- The part of the parser layout that an element of a list makes (sec-namespace-foreign-breakout): it is read at the place
    of the list when no element before it closed the open elements, else outside them. -/
theorem parse_split (c : Cx) (t : Tree V) : ∀ pre post : List (Tree V), ∃ a b,
    flat (parseL c (pre ++ t :: post)) = a ++ flat (parseN (if (parseL c pre).2 = none then c else c.stop) t) ++ b
  | [], post => by
    refine ⟨[], ?_⟩
    simp only [List.nil_append, parseL, ite_true]
    split
    · rename_i h
      exact ⟨flat (parseL c post), by simp only [flat, h, Option.getD_none, List.append_nil, List.append_assoc]⟩
    · rename_i o h
      exact ⟨(parseL c.stop post).1, by simp only [flat, h, Option.getD_some, List.append_assoc]⟩
  | x :: pre, post => by
    cases h : (parseN c x).2 with
    | none =>
      obtain ⟨a, b, h1⟩ := parse_split c t pre post
      refine ⟨(parseN c x).1 ++ a, b, ?_⟩
      simp only [flat] at h1
      simp only [List.cons_append, parseL, flat, h, List.append_assoc, h1]
    | some o =>
      obtain ⟨a, b, h1⟩ := parse_split c.stop t pre post
      rw [ite_eq_left (parseL_stop (stop_ns c) pre)] at h1
      refine ⟨(parseN c x).1 ++ o ++ a, b, ?_⟩
      rw [flat, parseL_stop (stop_ns c), Option.getD_none, List.append_nil] at h1
      simp only [List.cons_append, parseL, h, reduceCtorEq, ite_false]
      simp only [flat, Option.getD_some, h1, List.append_assoc]

/-! ## The elements outside foreign content -/

/-- A DOM element `name` with the data `d` directly in an element `pn` of the namespace `pns` with the data `dp` is outside
    foreign content (sec-namespace-foreign-breakout, cases 1 to 3). -/
def OutsideDom (pns : Ns) (pn : String) (dp : EData V) (name : String) (d : EData V) : Prop :=
  (pns = .svg ∧ (pn = "desc" ∨ pn = "title")) ∨
  (pns = .mathml ∧ pn = "annotation-xml" ∧ ∃ v, ("encoding", v) ∈ dp.attrs ∧ isHtmlEncoding v = true) ∨
  (pns = .mathml ∧ pn ∈ textPoints ∧ name.toLower ≠ "mglyph" ∧ name.toLower ≠ "malignmark") ∨
  breaks name d = true

/-- `t` is a node of the DOM `l`, at any depth (sec-namespace-foreign-breakout). -/
inductive Has (t : Tree V) : List (Tree V) → Prop
  | here {l : List (Tree V)} : t ∈ l → Has t l
  | deep {l kids : List (Tree V)} {ns : Ns} {n : String} {d : EData V} : .elem ns n d kids ∈ l → Has t kids → Has t l

theorem Has.mono {t : Tree V} {l l' : List (Tree V)} (h : Has t l) (hs : ∀ x ∈ l, x ∈ l') : Has t l' := by
  cases h with
  | here h => exact .here (hs _ h)
  | deep h h1 => exact .deep (hs _ h) h1

/-- An element that the parser reads as an HTML element (sec-namespace-foreign-breakout). -/
theorem flat_html {c : Cx} {ns : Ns} {name : String} {d : EData V} {kids : List (Tree V)}
    (h : enter c name d = none ∨ enter c name d = some (.html, .html)) :
    .elem .html name.toLower d (parseL .html kids).1 ∈ flat (parseN c (.elem ns name d kids)) := by
  rcases h with h | h
  · simp [parseN, h, flat]
  · simp only [parseN, h]
    split <;> simp [flat, localName]

/-- At a place outside the open foreign elements every element but `svg`, `math` and the glyph elements is an HTML element
    (sec-namespace-foreign-breakout). -/
theorem enter_stop {c : Cx} (hc : c.ns = none) {name : String} {d : EData V} (h1 : name.toLower ≠ "svg")
    (h2 : name.toLower ≠ "math") (h3 : c = .html ∨ name.toLower ≠ "mglyph" ∧ name.toLower ≠ "malignmark") :
    enter c name d = some (.html, .html) := by
  cases c with
  | html => simp [enter, h1, h2]
  | text =>
    have h3 := h3.resolve_left (by simp)
    simp [enter, h1, h2, h3]
  | _ => cases hc

theorem breaks_names {name : String} {d : EData V} (h : breaks name d = true) :
    name.toLower ≠ "svg" ∧ name.toLower ≠ "math" ∧ name.toLower ≠ "mglyph" ∧ name.toLower ≠ "malignmark" := by
  have key : ∀ s : String, breakNames.contains s = false → s ≠ "font" → name.toLower ≠ s := by
    rintro s h1 h2 rfl
    have h3 : (name.toLower == "font") = false := by simp [h2]
    simp only [breaks, h1, h3, Bool.false_and, Bool.or_self] at h
    cases h
  exact ⟨key _ (by decide) (by decide), key _ (by decide) (by decide), key _ (by decide) (by decide),
    key _ (by decide) (by decide)⟩

/-- An element of case 3 is an HTML element at every place (sec-namespace-foreign-breakout). -/
theorem enter_breaks (c : Cx) {name : String} {d : EData V} (h : breaks name d = true) :
    enter c name d = none ∨ enter c name d = some (.html, .html) := by
  obtain ⟨h1, h2, h3, h4⟩ := breaks_names h
  cases c with
  | html => exact .inr (enter_stop rfl h1 h2 (.inl rfl))
  | text => exact .inr (enter_stop rfl h1 h2 (.inr ⟨h3, h4⟩))
  | svg => simp [enter, h]
  | mathml => simp [enter, h]
  | anno => simp [enter, h, h1]

/-- **An element outside foreign content is an HTML element in the parser layout, with its content**
    (ns.foreign-breakout), wherever the parser reads its parent `P`: at a place of the namespace of `P`, or outside the open
    foreign elements. So the namespace that ns.children-svg and ns.children-mathml give is not the one that such an
    implementation gives. `svg` and `math` elements have their own namespace there. -/
theorem outside_html {pns : Ns} {pn : String} {dp : EData V} {name : String} {d : EData V}
    (h : OutsideDom pns pn dp name d) (h1 : name.toLower ≠ "svg") (h2 : name.toLower ≠ "math") {c : Cx}
    (hc : c.ns = none ∨ c.ns = some pns) {ns : Ns} {kids pre post : List (Tree V)} :
    Has (.elem .html name.toLower d (parseL .html kids).1)
      (flat (parseN c (.elem pns pn dp (pre ++ .elem ns name d kids :: post)))) := by
  -- the content of `P`, read at any place
  have inner : ∀ c' : Cx, (∀ x, x = c' ∨ x = c'.stop → enter x name d = none ∨ enter x name d = some (.html, .html)) →
      .elem .html name.toLower d (parseL .html kids).1 ∈ flat (parseL c' (pre ++ .elem ns name d kids :: post)) := by
    intro c' h3
    obtain ⟨a, b, h4⟩ := parse_split c' (.elem ns name d kids) pre post
    rw [h4]
    refine List.mem_append_left _ (List.mem_append_right _ (flat_html (h3 _ ?_)))
    split <;> simp
  -- what `P` makes contains its content
  have outer : ∀ n c', enter c pn dp = some (n, c') →
      .elem .html name.toLower d (parseL .html kids).1 ∈ flat (parseL c' (pre ++ .elem ns name d kids :: post)) →
      Has (.elem .html name.toLower d (parseL .html kids).1)
        (flat (parseN c (.elem pns pn dp (pre ++ .elem ns name d kids :: post)))) := by
    intro n c' h3 h4
    rcases List.mem_append.mp h4 with h4 | h4
    · refine .deep (ns := n) (n := localName pn n) (d := dp) (kids := (parseL c' (pre ++ .elem ns name d kids :: post)).1) ?_ (.here h4)
      simp only [parseN, h3]; split <;> simp [flat]
    · refine .here ?_
      simp only [parseN, h3]; split
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h4)
      · exact List.mem_append_right _ h4
  have html : enter c pn dp = none ∨ enter c pn dp = some (.html, .html) →
      Has (.elem .html name.toLower d (parseL .html kids).1)
        (flat (parseN c (.elem pns pn dp (pre ++ .elem ns name d kids :: post)))) := by
    intro h3
    refine .deep (flat_html h3) (.here ?_)
    have h4 := inner .html (by rintro x (rfl | rfl) <;> exact .inr (enter_stop rfl h1 h2 (.inl rfl)))
    rwa [flat, parseL_stop rfl, Option.getD_none, List.append_nil] at h4
  by_cases hb : breaks name d = true
  · cases he : enter c pn dp with
    | none => exact html (.inl he)
    | some r => exact outer _ _ he (inner _ fun x _ => enter_breaks x hb)
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, v, h3, h4⟩ | ⟨rfl, h, h3, h4⟩ | h
  · -- case 1, `desc` and `title`
    have hl : pn.toLower = pn ∧ pn ≠ "svg" ∧ pn ≠ "math" ∧ pn ≠ "mglyph" ∧ pn ≠ "malignmark" := by
      rcases h with rfl | rfl <;> decide +kernel
    rcases hc with hc | hc
    · exact html (.inr (enter_stop hc (by rw [hl.1]; exact hl.2.1) (by rw [hl.1]; exact hl.2.2.1)
        (.inr (by rw [hl.1]; exact hl.2.2.2))))
    · cases c with
      | svg t =>
        have hb : breaks pn dp = false := by
          have : breakNames.contains pn = false ∧ (pn == "font") = false := by rcases h with rfl | rfl <;> decide
          simp only [breaks, hl.1, this, Bool.false_and, Bool.or_self]
        refine outer .svg .html ?_ (inner .html (by rintro x (rfl | rfl) <;> exact .inr (enter_stop rfl h1 h2 (.inl rfl))))
        rcases h with rfl | rfl <;> simp only [enter, hb, hl.1] <;> rfl
      | _ => cases hc
  · -- case 1, `annotation-xml`
    have hl : "annotation-xml".toLower = "annotation-xml" := by decide +kernel
    rcases hc with hc | hc
    · exact html (.inr (enter_stop hc (by rw [hl]; decide) (by rw [hl]; decide) (.inr (by rw [hl]; decide))))
    · have hb : breaks "annotation-xml" dp = false := by
        have : breakNames.contains "annotation-xml" = false ∧ ("annotation-xml" == "font") = false := by decide
        simp only [breaks, hl, this, Bool.false_and, Bool.or_self]
      have hm : ∀ t, mathContent t "annotation-xml" dp = .html := by
        intro t
        have ha : dp.attrs.any (fun p => p.1 == "encoding" && isHtmlEncoding p.2) = true :=
          List.any_eq_true.mpr ⟨_, h3, by simp [h4]⟩
        have : textPoints.contains "annotation-xml" = false := by decide
        simp only [mathContent, hl, this, ha]; rfl
      refine outer .mathml .html ?_ (inner .html (by rintro x (rfl | rfl) <;> exact .inr (enter_stop rfl h1 h2 (.inl rfl))))
      cases c with
      | mathml t => simp only [enter, hb, hm]; rfl
      | anno t => simp only [enter, hb, hm, hl]; rfl
      | _ => cases hc
  · -- case 2
    have hl : pn.toLower = pn ∧ pn ≠ "svg" ∧ pn ≠ "math" ∧ pn ≠ "mglyph" ∧ pn ≠ "malignmark" ∧
        breakNames.contains pn = false ∧ (pn == "font") = false ∧ (pn == "svg") = false := by
      simp only [textPoints, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rcases hc with hc | hc
    · exact html (.inr (enter_stop hc (by rw [hl.1]; exact hl.2.1) (by rw [hl.1]; exact hl.2.2.1)
        (.inr (by rw [hl.1]; exact ⟨hl.2.2.2.1, hl.2.2.2.2.1⟩))))
    · have hb : breaks pn dp = false := by
        simp only [breaks, hl.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, Bool.false_and, Bool.or_self]
      have hm : ∀ t, mathContent t pn dp = .text := by
        intro t
        have : textPoints.contains pn = true := List.contains_iff_mem.mpr h
        simp only [mathContent, hl.1, this, ite_true]
      refine outer .mathml .text ?_ (inner .text (by
        rintro x (rfl | rfl) <;> exact .inr (enter_stop rfl h1 h2 (.inr ⟨h3, h4⟩))))
      cases c with
      | mathml t => simp only [enter, hb, hm]; rfl
      | anno t => simp only [enter, hb, hm, hl.1, hl.2.2.2.2.2.2.2]; rfl
      | _ => cases hc
  · exact absurd h hb

/-- The names that the parser rules for foreign content compare without case (sec-namespace-foreign-breakout). -/
def ruleNames : List String := ["svg", "font", "desc", "title", "annotation-xml"] ++ textPoints ++ breakNames

/-- A name that differs at most in case from a name of the parser rules is that name (sec-namespace-foreign-breakout): the
    clause compares names with case, the HTML parser without. -/
def CaseOk (n : String) : Prop := ∀ s ∈ ruleNames, n.toLower = s → n = s

/-- `CaseOk` holds for lowercase names and for the SVG and MathML element names, so also for `linearGradient` and the other
    names with capitals (sec-namespaces). -/
theorem caseOk_of {n : String} (h : n.toLower = n ∨ n ∈ Markup.svgNames ∨ n ∈ Markup.mathNames) : CaseOk n := by
  have h1 : ∀ n ∈ Markup.svgNames, ∀ s ∈ ruleNames, n.toLower = s → n = s := by decide +kernel
  have h2 : ∀ n ∈ Markup.mathNames, ∀ s ∈ ruleNames, n.toLower = s → n = s := by decide +kernel
  rcases h with h | h | h
  · intro s _ h3; rw [← h3, h]
  · exact h1 n h
  · exact h2 n h

theorem rule_text {s : String} (h : s ∈ textPoints) : s ∈ ruleNames :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem rule_break {s : String} (h : s ∈ breakNames) : s ∈ ruleNames := List.mem_append_right _ h

/-- The place inside an SVG or MathML element is a place of its namespace, except in the integration points
    (sec-namespace-foreign-breakout). -/
theorem enter_content {c c' : Cx} {pn : String} {dp : EData V} {pns : Ns} (hp : pns ≠ .html)
    (hf : pn.toLower ≠ "foreignobject") (hn : CaseOk pn) (he : enter c pn dp = some (pns, c')) :
    (c'.ns = some pns ∧ (∀ t, c' = .anno t → pn = "annotation-xml")) ∨ (pns = .svg ∧ (pn = "desc" ∨ pn = "title")) ∨
      (pns = .mathml ∧ pn = "annotation-xml" ∧ ∃ v, ("encoding", v) ∈ dp.attrs ∧ isHtmlEncoding v = true) ∨
      (pns = .mathml ∧ pn ∈ textPoints ∧ c' = .text) := by
  have own : ∀ t, (if pn.toLower == "svg" then some (Ns.svg, Cx.svg t)
      else if pn.toLower == "math" then some (Ns.mathml, Cx.mathml t) else some (Ns.html, Cx.html)) = some (pns, c') →
      c'.ns = some pns ∧ (∀ t, c' = .anno t → pn = "annotation-xml") := by
    intro t h
    split at h
    · cases h; exact ⟨rfl, fun _ h => by cases h⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ h => by cases h⟩
      · cases h; exact absurd rfl hp
  have math : ∀ t, some (Ns.mathml, mathContent t pn dp) = some (pns, c') →
      (c'.ns = some pns ∧ (∀ t, c' = .anno t → pn = "annotation-xml")) ∨ (pns = .svg ∧ (pn = "desc" ∨ pn = "title")) ∨
      (pns = .mathml ∧ pn = "annotation-xml" ∧ ∃ v, ("encoding", v) ∈ dp.attrs ∧ isHtmlEncoding v = true) ∨
      (pns = .mathml ∧ pn ∈ textPoints ∧ c' = .text) := by
    intro t h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold mathContent
    split
    · rename_i h
      have h := List.contains_iff_mem.mp h
      exact .inr (.inr (.inr ⟨rfl, by rw [hn _ (rule_text h) rfl]; exact h, rfl⟩))
    · split
      · rename_i h
        have h : pn = "annotation-xml" := hn _ (by decide) (by simpa using h)
        split
        · rename_i h1
          obtain ⟨⟨k, v⟩, h2, h3⟩ := List.any_eq_true.mp h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          obtain ⟨rfl, h3⟩ := h3
          exact .inr (.inr (.inl ⟨rfl, h, v, h2, h3⟩))
        · exact .inl ⟨rfl, fun _ _ => h⟩
      · exact .inl ⟨rfl, fun _ h => by cases h⟩
  cases c with
  | html => exact .inl (own _ he)
  | text =>
    simp only [enter] at he
    split at he
    · cases he; exact .inl ⟨rfl, fun _ h => by cases h⟩
    · exact .inl (own _ he)
  | svg t =>
    simp only [enter] at he
    split at he
    · cases he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      split
      · rename_i h
        simp only [Bool.or_eq_true, beq_iff_eq, hf, or_false] at h
        exact .inr (.inl ⟨rfl, h.imp (hn _ (by decide)) (hn _ (by decide))⟩)
      · exact .inl ⟨rfl, fun _ h => by cases h⟩
  | mathml t =>
    simp only [enter] at he
    split at he
    · cases he
    · exact math t he
  | anno t =>
    simp only [enter] at he
    split at he
    · cases he; exact .inl ⟨rfl, fun _ h => by cases h⟩
    · split at he
      · cases he
      · exact math t he

/-- **A child that is not outside foreign content stays in its parent, with the namespace of the parent** (ns.children-svg,
    ns.children-mathml, ns.nested-foreign, in the parser layout): `P` is an SVG or MathML element other than
    `foreignObject` that the parser reads as such, and no node before `E` closed `P`. An `svg` child of `annotation-xml` is
    an SVG element for the parser. -/
theorem inside_stays {pns : Ns} {pn : String} {dp : EData V} {name : String} {d : EData V} (hp : pns ≠ .html)
    (hf : pn.toLower ≠ "foreignobject") (hn : CaseOk pn) (h : ¬ OutsideDom pns pn dp name d)
    (ha : pn = "annotation-xml" → name.toLower ≠ "svg") {c c' : Cx} (he : enter c pn dp = some (pns, c'))
    {ns : Ns} {kids pre post : List (Tree V)} (hq : (parseL c' pre).2 = none) :
    ∃ a b rest kids', (parseN c (.elem pns pn dp (pre ++ .elem ns name d kids :: post))).1 =
      .elem pns pn dp (a ++ .elem pns name d kids' :: b) :: rest := by
  have hb : breaks name d = false := by
    cases hb : breaks name d with
    | false => rfl
    | true => exact absurd (.inr (.inr (.inr hb))) h
  have hloc : ∀ n : String, localName n pns = n := fun n => by unfold localName; rw [ite_eq_right hp]
  have h1 : ∃ c'', enter c' name d = some (pns, c'') := by
    rcases enter_content hp hf hn he with ⟨h1, h2⟩ | h1 | h1 | ⟨h1, h2, h3⟩
    · cases c' with
      | svg t => cases h1; exact ⟨_, by simp only [enter, hb, Bool.false_eq_true, ite_false]; rfl⟩
      | mathml t => cases h1; exact ⟨_, by simp only [enter, hb, Bool.false_eq_true, ite_false]; rfl⟩
      | anno t =>
        cases h1
        exact ⟨_, by simp only [enter, hb, Bool.false_eq_true, beq_iff_eq, ha (h2 t rfl), ite_false]; rfl⟩
      | _ => cases h1
    · exact absurd (.inl h1) h
    · exact absurd (.inr (.inl h1)) h
    · subst h1 h3
      have h4 : name.toLower = "mglyph" ∨ name.toLower = "malignmark" := by
        by_cases h5 : name.toLower = "mglyph"
        · exact .inl h5
        · by_cases h6 : name.toLower = "malignmark"
          · exact .inr h6
          · exact absurd (.inr (.inr (.inl ⟨rfl, h2, h5, h6⟩))) h
      exact ⟨.mathml true, by rcases h4 with h4 | h4 <;> simp only [enter, h4] <;> rfl⟩
  obtain ⟨c'', h1⟩ := h1
  have h2 : ∃ kids' rest, (parseN c' (.elem ns name d kids)).1 = .elem pns name d kids' :: rest := by
    simp only [parseN, h1, hloc]; split <;> exact ⟨_, _, rfl⟩
  have h3 : ∀ pre : List (Tree V), (parseL c' pre).2 = none → ∃ a b kids',
      (parseL c' (pre ++ .elem ns name d kids :: post)).1 = a ++ .elem pns name d kids' :: b := by
    intro pre
    induction pre with
    | nil =>
      intro _
      obtain ⟨kids', rest, h2⟩ := h2
      simp only [List.nil_append, parseL]
      split <;> simp only [h2] <;> exact ⟨[], _, kids', rfl⟩
    | cons x pre ih =>
      intro hq
      simp only [parseL] at hq
      split at hq
      · rename_i h4
        obtain ⟨a, b, kids', h5⟩ := ih hq
        exact ⟨(parseN c' x).1 ++ a, b, kids', by simp only [List.cons_append, parseL, h4, h5, List.append_assoc]⟩
      · cases hq
  obtain ⟨a, b, kids', h3⟩ := h3 pre hq
  simp only [parseN, he, hloc, h3]
  split <;> exact ⟨a, b, _, kids', rfl⟩

end SvelteRender.Pkg02Markup13
