/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the regular elements of the abstract syntax of a
  component (`Build.construct`, which `svelte-model ast` runs), at every depth, in terms of the source
  text: their tags and contents (sec-elements-syntax, sec-void-elements, sec-self-closing-tags,
  sec-raw-text-elements), and the elements that are closed implicitly
  (sec-implicitly-closed-elements).
-/
import SvelteSyntax.Pkg02Markup03Lists

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_ref Tree Occurs fragmentsOf Runs chunkNode)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg09ControlFlow01 (r16)

variable {X : Ext} {C : Ctx} {root : PNode}

/-! ## The content of an element -/

/-- The nodes `l` follow each other from `a` to `b` (sec-tree-construction). -/
inductive Tiles : Nat → Nat → List Node → Prop
  | nil {a} : Tiles a a []
  | cons {a k b n l} : nodeSpan n = ⟨a, k⟩ → Tiles k b l → Tiles a b (n :: l)

theorem Tiles.unique {l : List Node} : ∀ {a b b'}, Tiles a b l → Tiles a b' l → b = b' := by
  induction l with
  | nil => intro a b b' h1 h2; cases h1; cases h2; rfl
  | cons n l ih =>
    intro a b b' h1 h2
    cases h1 with
    | cons h3 h4 => cases h2 with
      | cons h5 h6 => rw [h3] at h5; cases h5; exact ih h4 h6

theorem kids_tiles (H : Good C.S X root) (hk : Ok root) {w p a b ts} (h : Kids C.S X w p a b ts) :
    (∀ c ∈ ts, Part root c) → Tiles a b (ts.map (nodeD C)) := by
  induction h with
  | nil => intro _; exact .nil
  | omitted _ h ih =>
    intro hp
    have hq := hp _ (List.mem_cons_self ..)
    refine .cons ?_ (ih fun c hc => hp c (List.mem_cons_of_mem _ hc))
    rw [nodeD_eq (part_complete hk hq)]
    exact case_span (node_case H hq (.inr rfl) _)
  | node _ _ h ih =>
    intro hp
    have hq := hp _ (List.mem_cons_self ..)
    refine .cons ?_ (ih fun c hc => hp c (List.mem_cons_of_mem _ hc))
    rw [nodeD_eq (part_complete hk hq)]
    exact case_span (node_case H hq (.inl rfl) _)

/-- Why the content of a regular element with the name `w` ends at `t`, and where the element ends
    (sec-elements-syntax, sec-implicitly-closed-elements). -/
inductive EndAt (S : Array Nat) (w : List Nat) (t : Nat) : Nat → ElementEnd → Prop
  /-- its own end tag, which it includes -/
  | endTag {g} : EndTagAt S t w g → EndAt S w t (g + 1) .endTag
  /-- the end tag of another element, which it does not include -/
  | otherEndTag : S[t]? = some 60 → S[t + 1]? = some 47 → endName S t ≠ w → EndAt S w t t .implicit
  /-- a start tag that closes it, which it does not include -/
  | startTag {c} : TagAt S t c → closesByStartTag w c = true → EndAt S w t t .implicit

theorem EndAt.ending {S : Array Nat} {w : List Nat} {t j : Nat} {en : ElementEnd} (h : EndAt S w t j en) :
    en = .endTag ∨ en = .implicit := by cases h <;> simp

/-- **A regular element after its start tag**, which has the name `w` and ends in front of `/>` or `>` at
    `m` (sec-elements-syntax). -/
inductive AfterTag (C : Ctx) (X : Ext) (e : Element) (w : List Nat) (m : Nat) : Prop
  /-- a self-closing element (sec-self-closing-tags) -/
  | self : C.S[m]? = some 47 → C.S[m + 1]? = some 62 → e.span.stop = m + 2 → e.ending = .selfClosing →
      e.children = [] → AfterTag C X e w m
  /-- a void element (sec-void-elements) -/
  | void : isWord w voidWords = true → C.S[m]? = some 62 → e.span.stop = m + 1 → e.ending = .void →
      e.children = [] → AfterTag C X e w m
  /-- a nested `script` or `style` element (sec-raw-text-elements): the text up to the first `</w>` -/
  | raw {t} : isWord w rawWords = true → C.S[m]? = some 62 → m + 1 ≤ t →
      litAt C.S false (rawClose w) t = true →
      (∀ x, m + 1 ≤ x → x < t → litAt C.S false (rawClose w) x = false) → e.span.stop = t + w.length + 3 →
      e.ending = .endTag →
      e.children = [.text { raw := C.str (m + 1) t, data := C.str (m + 1) t, span := ⟨m + 1, t⟩ }] →
      AfterTag C X e w m
  /-- a `textarea` (sec-raw-text-elements): texts, in which neither `{` nor an end tag begins, and
      expression tags, up to an end tag -/
  | area {t chs} : w = Pkg02Markup02.textarea → C.S[m]? = some 62 → AreaEndAt C.S t e.span.stop →
      e.ending = .endTag →
      Runs C (Pkg02Markup02.areaMode (e.children.any Pkg02Markup02.isExprTag)) (m + 1) t chs →
      e.children = chs.map chunkNode →
      (∀ x, .text x ∈ e.children → ∀ k, x.span.start ≤ k → k < x.span.stop → AreaText C.S k) →
      (∀ x, .expressionTag x ∈ e.children → ExprAt C.S X x.span.start x.span.stop) → AfterTag C X e w m
  /-- every other element: its nodes follow each other up to its end -/
  | content {t} : Normal w → C.S[m]? = some 62 → Tiles (m + 1) t e.children → EndAt C.S w t e.span.stop e.ending →
      AfterTag C X e w m

/-- The texts of the content of a `textarea` (sec-raw-text-elements). -/
theorem area_texts {a b : Nat} {ts : Forest} (h : Area C.S X a b ts) (inAttribute : Bool) :
    ∀ (es : List (Js × Span)), es.map (·.2) = ts.map spanOf → ∀ raw data sp,
      .text raw data sp ∈ chunksIn C inAttribute a b es → ∀ k, sp.start ≤ k → k < sp.stop → AreaText C.S k := by
  unfold chunksIn
  simp only
  induction h with
  | nil h1 h2 =>
    intro es he raw data sp hm
    cases es with
    | cons => cases he
    | nil =>
      unfold chunksIn.go at hm
      split at hm
      · cases List.mem_singleton.mp hm; exact h2
      · cases hm
  | cons h1 h2 _ _ ih =>
    intro es he raw data sp hm
    cases es with
    | nil => cases he
    | cons e es =>
      obtain ⟨e, sp'⟩ := e
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      unfold chunksIn.go at hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (hm | hm) | hm
      · split at hm
        · cases List.mem_singleton.mp hm; exact h2
        · cases hm
      · cases hm
      · exact ih es he raw data sp hm

theorem area_labels {S : Array Nat} {a b : Nat} {ts : Forest} (h : Area S X a b ts) :
    (ts.filter fun c => [Label.nt NT.AttributeValueExpression].contains c.label) = ts := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => rw [List.filter_cons, ite_eq_left (by rfl), ih]

theorem area_exprs {S : Array Nat} {a b : Nat} {ts : Forest} (h : Area S X a b ts) : ∀ q ∈ ts, ExprAt S X q.start q.stop := by
  induction h with
  | nil => simp
  | cons _ _ h _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    · exact ih q hq

theorem area_spans {n i j a b : Nat} {ts : Forest} (h : Area C.S X a b ts) (hk : Ok (.node n i j ts)) :
    (((picks [.nt NT.AttributeValueExpression] ts).map fun c => aveExpr C c.1 (child_ok hk c.2.1)).map (·.2)) = ts.map spanOf := by
  rw [List.map_map]
  refine (List.map_congr_left (g := fun c => spanOf c.1) ?_).trans ((picks_map _ spanOf ts).trans (by rw [area_labels h]))
  rintro ⟨q, hq, hl⟩ -
  cases q with
  | ext => rfl
  | node n i j us =>
    have : n = NT.AttributeValueExpression := by simpa [PNode.label] using hl
    subst this; rfl

/-- **Regular elements** (sec-elements-syntax, markup.element.syntax), for every source text, all answers
    `X` of the external nonterminals, and every regular element of a component, at any depth: it begins
    with `<`, its tag name and a start tag, whose attributes it has (`StartAt`), and ends as `AfterTag`
    describes: with its content and its end tag, except for self-closing, void, raw text and implicitly
    closed elements. -/
theorem regular_element {c : Component} (h : construct C X = some c) {md : Pkg02Markup02.Mode} {e : Element}
    (ho : Occurs c md (.element e)) (hr : e.form = .regular) :
    ∃ w m, StartAt C X e e.span.start w m ∧ AfterTag C X e w m := by
  obtain ⟨root, cs, H⟩ := construct_source h
  rcases occurs_sourced H ho with ⟨i, j, hc⟩ | ⟨-, hc, -⟩
  · cases hc with
    | other h => exact absurd hr h
    | tag _ _ _ _ _ h _ => exact absurd rfl (h e)
    | block _ _ _ _ h _ _ => exact absurd rfl (h e)
    | @regular _ w m _ hs h1 h2 =>
      refine ⟨w, m, by rw [hs]; exact h1, ?_⟩
      cases h2 with
      | self a b c d => exact .self a b (by rw [hs]) c d
      | void a b c d => exact .void a b (by rw [hs]) c d
      | raw a b c d f g i => exact .raw a b c d f (by rw [hs]) g i
      | @area t j ts a b c d f g =>
        obtain ⟨hk, g⟩ := g
        obtain ⟨chs, g1, g2, -⟩ := Pkg02Markup02.textareaContent_ok (C := C) hk
        refine .area a b (by rw [hs]; exact d) f (by rw [g]; exact g1) (by rw [g]; exact g2) ?_ ?_
        rotate_left
        · intro x hx
          rw [g] at hx
          unfold textareaContent at hx
          simp only at hx
          obtain ⟨ch, hch, he⟩ := List.mem_map.mp hx
          cases ch with
          | text => cases he
          | expression e' sp =>
            cases he
            have h3 := List.mem_map_of_mem (f := fun p : Js × Span => p.2) (Pkg02Markup02.chunksIn_js.mp hch)
            rw [area_spans c hk] at h3
            obtain ⟨q, hq, h3⟩ := List.mem_map.mp h3
            have := area_exprs c q hq
            simp only at h3
            rw [← h3]; exact this
        intro x hx
        rw [g] at hx
        unfold textareaContent at hx
        simp only at hx
        obtain ⟨ch, hch, he⟩ := List.mem_map.mp hx
        cases ch with
        | expression => cases he
        | text raw data sp =>
          cases he
          refine area_texts c _ _ ?_ raw data sp hch
          exact area_spans c hk
      | content a b c d =>
        obtain ⟨ts, c1, c2, c3⟩ := c
        refine .content a b (by rw [c3]; exact kids_tiles H.good H.ok c1 c2) ?_
        rw [hs]
        cases hee : e.ending with
        | endTag => rw [hee] at d; cases d with | endTag h => exact .endTag h
        | implicit =>
          rw [hee] at d
          cases d with
          | otherEndTag h1 h2 h3 => exact .otherEndTag h1 h2 h3
          | startTag h1 h2 => exact .startTag h1 h2
        | selfClosing => rw [hee] at d; cases d
        | void => rw [hee] at d; cases d
  · exact absurd rfl (hc e)

/-! ## Void, self-closing and raw text elements -/

variable {c : Component} {md : Pkg02Markup02.Mode} {e : Element}

/-- **markup.void.case-sensitive**: a tag name is a void element name exactly when it is one of the
    sixteen names, as written, or an ASCII case-insensitive match for `!doctype`; for example `bR` is
    not. -/
theorem void_name_iff (s : String) : isVoidName s = true ↔
    s ∈ ["area", "base", "br", "col", "command", "embed", "hr", "img", "input", "keygen", "link", "meta",
      "param", "source", "track", "wbr"] ∨ (stringToCps s).map lowerAscii = stringToCps "!doctype" := by
  unfold isVoidName voidNames
  rw [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]

/-- **markup.void.no-content, markup.void.case-sensitive**: a regular element with a void element name
    has no content and no end tag: it ends with its start tag, at the `/>` or the `>` that follows the
    attributes at `m`. An element with any other name is void in neither case. -/
theorem void_element (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular) :
    ∃ w m, StartAt C X e e.span.start w m ∧
      (isVoidName e.name = true → e.children = [] ∧
        ((C.S[m]? = some 62 ∧ e.span.stop = m + 1 ∧ e.ending = .void) ∨
          (C.S[m]? = some 47 ∧ C.S[m + 1]? = some 62 ∧ e.span.stop = m + 2 ∧ e.ending = .selfClosing))) ∧
      (isVoidName e.name = false → e.ending ≠ .void ∧
        (C.S[m]? = some 62 → e.ending = .endTag ∨ e.ending = .implicit)) := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  refine ⟨w, m, h1, ?_⟩
  rw [h1.name, isVoid_name]
  cases h2 with
  | self a b d f g => exact ⟨fun _ => ⟨g, .inr ⟨a, b, d, f⟩⟩, fun _ => ⟨by rw [f]; simp, fun h => by rw [a] at h; cases h⟩⟩
  | void a b d f g => exact ⟨fun _ => ⟨g, .inl ⟨b, d, f⟩⟩, fun h => by rw [a] at h; cases h⟩
  | raw a _ _ _ _ _ f =>
    refine ⟨fun hv => ?_, fun _ => ⟨by rw [f]; simp, fun _ => .inl f⟩⟩
    rw [isWord_plain (by decide +kernel)] at a
    have := List.all_eq_true.mp (show rawWords.all (fun p => !isWord p.1 voidWords) = true by decide +kernel) _ a
    simp [hv] at this
  | area a _ _ f =>
    refine ⟨fun hv => ?_, fun _ => ⟨by rw [f]; simp, fun _ => .inl f⟩⟩
    rw [a, show isWord Pkg02Markup02.textarea voidWords = false by decide +kernel] at hv; cases hv
  | content a _ _ f =>
    refine ⟨fun hv => (by rw [a.1] at hv; cases hv), fun _ => ?_⟩
    rcases f.ending with h | h <;> simp [h]

/-- **markup.self-closing.empty**: a regular element whose start tag ends with `/>` has empty content
    and no end tag, whatever its name: it ends there. No other element is self-closing. -/
theorem self_closing_element (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular) :
    ∃ w m, StartAt C X e e.span.start w m ∧
      ((C.S[m]? = some 47 ∧ C.S[m + 1]? = some 62) ∨ C.S[m]? = some 62) ∧
      (C.S[m]? = some 47 → e.children = [] ∧ e.ending = .selfClosing ∧ e.span.stop = m + 2) ∧
      (e.ending = .selfClosing → C.S[m]? = some 47) := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  have key : C.S[m]? = some 62 → e.ending ≠ .selfClosing →
      ((C.S[m]? = some 47 ∧ C.S[m + 1]? = some 62) ∨ C.S[m]? = some 62) ∧
      (C.S[m]? = some 47 → e.children = [] ∧ e.ending = .selfClosing ∧ e.span.stop = m + 2) ∧
      (e.ending = .selfClosing → C.S[m]? = some 47) :=
    fun a b => ⟨.inr a, fun h => (by rw [a] at h; cases h), fun h => absurd h b⟩
  refine ⟨w, m, h1, ?_⟩
  cases h2 with
  | self a b d f g => exact ⟨.inl ⟨a, b⟩, fun _ => ⟨g, f, d⟩, fun _ => a⟩
  | void _ b _ f => exact key b (by rw [f]; simp)
  | raw _ b _ _ _ _ f => exact key b (by rw [f]; simp)
  | area _ b _ f => exact key b (by rw [f]; simp)
  | content _ b _ f => exact key b (by rcases f.ending with h | h <;> simp [h])

/-- **markup.raw-text.content**: the content of a nested `script` or `style` element that is not
    self-closing is a single text node with the source text from the `>` at `m` up to the first
    `</script>` (`</style>`) at `t`, code point by code point (`rawClose`: `</`, the name, `>`), as it
    is written, without expression tags or decoding; the element ends with that end tag. -/
theorem raw_text_element (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    {s : String} (hs : s = "script" ∨ s = "style") (hn : e.name = s) (hc : e.ending ≠ .selfClosing) :
    ∃ m t, StartAt C X e e.span.start (stringToCps s) m ∧ C.S[m]? = some 62 ∧ m + 1 ≤ t ∧
      litAt C.S false (stringToCps ("</" ++ s ++ ">")) t = true ∧
      (∀ x, m + 1 ≤ x → x < t → litAt C.S false (stringToCps ("</" ++ s ++ ">")) x = false) ∧
      e.children = [.text { raw := C.str (m + 1) t, data := C.str (m + 1) t, span := ⟨m + 1, t⟩ }] ∧
      e.span.stop = t + s.length + 3 := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  have hw : w = stringToCps s := by
    have := h1.name
    rw [hn] at this
    exact (Pkg02Markup02.cps_eq (by rcases hs with rfl | rfl <;> decide)).mp this.symm
  have hrw : rawClose (stringToCps s) = stringToCps ("</" ++ s ++ ">") := by rcases hs with rfl | rfl <;> decide
  have hl : (stringToCps s).length = s.length := by rcases hs with rfl | rfl <;> decide
  subst hw
  have hraw : isWord (stringToCps s) rawWords = true := by rcases hs with rfl | rfl <;> decide +kernel
  cases h2 with
  | self _ _ _ f => exact absurd f hc
  | void a =>
    have : isWord (stringToCps s) voidWords = false := by rcases hs with rfl | rfl <;> decide +kernel
    rw [this] at a; cases a
  | @raw t _ b d f g i _ k => exact ⟨m, t, h1, b, d, by rw [← hrw]; exact f, by rw [← hrw]; exact g, k, by rw [i, hl]⟩
  | area a => exact absurd a (by rcases hs with rfl | rfl <;> decide)
  | content a => rw [a.2.1] at hraw; cases hraw

/-- **markup.textarea.content**: the content of a `textarea` element that is not self-closing lies
    between the `>` of its start tag at `m` and an end tag at `t`, a match of the regular expression
    `</textarea(\s[^>]*)?>` with flag `i` (`AreaEndAt`), with which the element ends. The content is
    text and expression tags, one after the other (`Runs`); no `{` and no such end tag begins in a text,
    so that the end tag at `t` is the first one that is not inside an expression tag. Nothing else is
    recognized: every child is a text or an expression tag. -/
theorem textarea_element (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    (hn : e.name = "textarea") (hc : e.ending ≠ .selfClosing) :
    ∃ m t chs, StartAt C X e e.span.start Pkg02Markup02.textarea m ∧ C.S[m]? = some 62 ∧
      AreaEndAt C.S t e.span.stop ∧
      Runs C (Pkg02Markup02.areaMode (e.children.any Pkg02Markup02.isExprTag)) (m + 1) t chs ∧
      e.children = chs.map chunkNode ∧
      (∀ x, .text x ∈ e.children → ∀ k, x.span.start ≤ k → k < x.span.stop → AreaText C.S k) ∧
      (∀ x, .expressionTag x ∈ e.children → ExprAt C.S X x.span.start x.span.stop) ∧
      ∀ n ∈ e.children, (∃ x, n = .text x) ∨ ∃ x, n = .expressionTag x := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  have hw : w = Pkg02Markup02.textarea := by
    have := h1.name
    rw [hn] at this
    exact (Pkg02Markup02.cps_eq (by decide)).mp this.symm
  subst hw
  cases h2 with
  | self _ _ _ f => exact absurd f hc
  | void a => exact absurd a (by decide +kernel)
  | raw a => exact absurd a (by decide +kernel)
  | @area t chs _ b d _ g i j k =>
    refine ⟨m, t, chs, h1, b, d, g, i, j, k, ?_⟩
    intro n hn
    rw [i] at hn
    obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hn
    cases ch with
    | text raw data sp => exact .inl ⟨_, rfl⟩
    | expression e sp => exact .inr ⟨_, rfl⟩
  | content a => exact absurd rfl a.2.2

/-! ## End tags -/

theorem end_unique {S : Array Nat} {t : Nat} {n : List Nat} {g g' : Nat} (h : EndTagAt S t n g) (h' : EndTagAt S t n g') : g = g' := by
  have key : ∀ {g g'}, EndTagAt S t n g → EndTagAt S t n g' → ¬ g < g' := by
    intro g g' h h' hl
    obtain ⟨c, hc, hw⟩ := h'.space.2.1 g h.space.1 hl
    rw [h.gt] at hc; cases hc; exact gt_not_ws hw
  have h1 := key h h'
  have h2 := key h' h
  omega

/-- **markup.element.end-tag-whitespace, markup.element.end-tag-case**: a regular element that is not
    self-closing, void, `script`, `style` or `textarea` and that ends with an end tag ends with `</`,
    the tag name exactly as in the start tag, only white space, and `>`. So the end tag has no
    attributes and no `/`. -/
theorem end_tag (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    (he : e.ending = .endTag) (hn : e.name ≠ "script" ∧ e.name ≠ "style" ∧ e.name ≠ "textarea") :
    ∃ w m t g, StartAt C X e e.span.start w m ∧ Tiles (m + 1) t e.children ∧
      litAt C.S false (60 :: 47 :: w) t = true ∧ WsRun C.S (t + 2 + w.length) g ∧ C.S[g]? = some 62 ∧
      e.span.stop = g + 1 := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  have hname := h1.name
  cases h2 with
  | self _ _ _ f => rw [he] at f; cases f
  | void _ _ _ f => rw [he] at f; cases f
  | raw a =>
    rw [← isRaw_name, ← hname] at a
    simp only [Bool.or_eq_true, beq_iff_eq] at a
    rcases a with a | a
    · exact absurd a hn.1
    · exact absurd a hn.2.1
  | area a => rw [a] at hname; exact absurd hname hn.2.2
  | @content t _ _ a b =>
    rw [he] at b
    generalize hq : e.span.stop = q at b
    cases b with
    | @endTag g b =>
      exact ⟨w, m, t, g, h1, a, Pkg09ControlFlow01.litAt_cons.mpr ⟨b.lt, Pkg09ControlFlow01.litAt_cons.mpr ⟨b.slash, b.name⟩⟩,
        b.space, b.gt, rfl⟩

/-- **markup.element.end-tag-case, html.autoclose.end-tag**: which end tag closes an element. Where the
    content of a regular element with the name `w` ends at an end tag of any name `n`, it is the end tag
    of the element if `n` is `w`, code point by code point, and otherwise the element ends in front of
    it. So `</P>` does not close a `p` element. -/
theorem end_tag_names (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    (hc : e.ending ≠ .selfClosing ∧ e.ending ≠ .void) (hn : e.name ≠ "script" ∧ e.name ≠ "style" ∧ e.name ≠ "textarea") :
    ∃ w m t, StartAt C X e e.span.start w m ∧ C.S[m]? = some 62 ∧ Tiles (m + 1) t e.children ∧
      ∀ n g, EndTagAt C.S t n g →
        (n = w ∧ e.ending = .endTag ∧ e.span.stop = g + 1) ∨ (n ≠ w ∧ e.ending = .implicit ∧ e.span.stop = t) := by
  obtain ⟨w, m, h1, h2⟩ := regular_element h ho hr
  have hname := h1.name
  cases h2 with
  | self _ _ _ f => exact absurd f hc.1
  | void _ _ _ f => exact absurd f hc.2
  | raw a =>
    rw [← isRaw_name, ← hname] at a
    simp only [Bool.or_eq_true, beq_iff_eq] at a
    rcases a with a | a
    · exact absurd a hn.1
    · exact absurd a hn.2.1
  | area a => rw [a] at hname; exact absurd hname hn.2.2
  | @content t _ a2 a b =>
    refine ⟨w, m, t, h1, a2, a, fun n g hg => ?_⟩
    generalize e.span.stop = q at b ⊢
    generalize e.ending = en at b ⊢
    cases b with
    | endTag b =>
      have hw : n = w := by rw [← hg.endName, b.endName]
      subst hw
      exact .inl ⟨rfl, rfl, by rw [end_unique hg b]⟩
    | otherEndTag _ _ b => exact .inr ⟨by rw [← hg.endName]; exact b, rfl, rfl⟩
    | startTag b => exact absurd hg.slash b.second

end SvelteSyntax.Pkg02Markup03
