/-
  Annex D.4 (SvelteSyntax), work package 02-markup-04: the requirements on attributes
  (sec-attributes-syntax, sec-attribute-values) and on the classification of elements
  (sec-element-classification), for whole components.

  The theorems on every element say what an attribute or an element of an accepted source text is, at any
  depth. The theorems on acceptance (`tag_component`) say that a source text with such a start tag has an
  abstract syntax, and which. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg02Markup04Class
import SvelteSyntax.Pkg14ElementDirectives02Doc
import SvelteSyntax.Pkg02Markup03Compose
import SvelteSyntax.Pkg00Front03Attr

namespace SvelteSyntax.Pkg02Markup04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsRun WsAt)
open SvelteSyntax.Pkg00Front03 (T eItem eValue eJs noSpan)
open SvelteSyntax.Pkg02Markup02 (Occurs Mode)
open SvelteSyntax.Pkg02Markup03 (TagAt RegularTag Opens)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop Letters)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run NameChar Known Agrees Braced ValueEnd quoteCp exprOf exprLeaf Tag tail F parseForest_of
  element_regular element_component element_special tagged_selfClosing ws_run_exists litAt_one)
open SvelteSyntax.Pkg14ElementDirectives02 (startOf componentOf elementOf rootNode elementNode mt_component known_name AttachText)

variable {X : Ext} {C : Ctx} {P : Props}

/-! ## Acceptance -/

/-- The source text is one self-closing element `<tag ... />` whose start tag ends at `m`; `tag` is
    `input`, a component or a special element, with a space after its name. (`opens_of` is for elements
    with any name, in any place.) -/
structure OneTag (C : Ctx) (X : Ext) (t : Tag) (m : Nat) : Prop where
  start : Agrees (startOf t) C.S X 0
  slash : C.S[m]? = some 47
  close : C.S[m + 1]? = some 62
  size : C.S.size = m + 2

/-- **A start tag with any items is accepted, with exactly these items** (attr.syntax.separator,
    attr.syntax.comments, sec-attributes-syntax): a source text `<tag ... />` whose start tag has the text of
    `TagItems` has an abstract syntax, and it is the component whose template is this element with these
    attributes, spread attributes, directives and attachments, in source order. -/
theorem tag_component (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {t : Tag} {m : Nat} (ho : OneTag C X t m)
    {ds : List AttrItem} (hi : TagItems C X m t.nameEnd ds) : construct C X = some (componentOf C t m ds) := by
  obtain ⟨hs, h47, h62, hsize⟩ := ho
  have ht : Agrees tail C.S X m := by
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
  obtain ⟨q, its, hany, hw, hl, hd⟩ := tagItems_match hX hU hi
  obtain ⟨ncs, hc⟩ := mt_component t hs hany hw ht
  have hp := parseForest_of hX (hsize ▸ hc)
  have hroot : Ok (rootNode t m ncs its) :=
    completeL_mem (MatchT.complete reqs_sound hc rfl) _ List.mem_cons_self
  unfold construct
  rw [hp]
  have hbuild : build C [rootNode t m ncs its] = some (component C (rootNode t m ncs its) hroot) := by
    unfold build; exact dite_eq_left hroot
  refine hbuild.trans (congrArg some ?_)
  unfold rootNode at hroot ⊢
  have hnode := child_ok hroot List.mem_cons_self
  have helem := child_ok hnode List.mem_cons_self
  have htag := child_ok helem List.mem_cons_self
  have e1 : node C (.node NT.Node 0 (m + 2) [.node NT.Element 0 (m + 2) [elementNode t m ncs its]]) hnode =
      inner C (.node NT.Element 0 (m + 2) [elementNode t m ncs its]) helem := by
    rw [node]; rfl
  have e2 : inner C (.node NT.Element 0 (m + 2) [elementNode t m ncs its]) helem =
      .element (element C (elementNode t m ncs its) htag) := by
    cases t <;> (rw [inner]; rfl)
  have e4 : ∀ hstag : Ok (.node NT.StartTag t.nameEnd m its),
      startTag C (.node NT.StartTag t.nameEnd m its) hstag = ds := fun h => (startTag_eq hl h).trans hd
  have h2 : C.startsWith m "/>" = true := Pkg02Markup03.starts_slash.mpr ⟨h47, h62⟩
  have hname : C.str 1 t.nameEnd = t.name := by
    unfold Ctx.str Ctx.cps
    rw [known_name t hs]
    cases t <;> decide +kernel
  have e5 : element C (elementNode t m ncs its) htag = elementOf t m ds := by
    have h5 : ∀ (n : Nat) (h : Ok (.node n 0 (m + 2)
        [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd m its])),
        tagged C (.node n 0 (m + 2)
          [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd m its]) h t.form =
        elementOf t m ds := by
      intro n h
      have hstag : Ok (.node NT.StartTag t.nameEnd m its) :=
        child_ok h (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [tagged_selfClosing C _ h hstag h2, hname, e4]; rfl
    cases t with
    | input => exact (element_regular C htag).trans (h5 _ htag)
    | component => exact (element_component C htag).trans (h5 _ htag)
    | _ => exact (element_special C (by decide) htag).trans (h5 _ _)
  have e6 : component C (.node NT.Component 0 (m + 2)
      [.node NT.Node 0 (m + 2) [.node NT.Element 0 (m + 2) [elementNode t m ncs its]]]) hroot =
      { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [],
        options := [node C (.node NT.Node 0 (m + 2) [.node NT.Element 0 (m + 2) [elementNode t m ncs its]]) hnode].filterMap
          fun | .element e => if e.form == .options then some e else none
              | _ => none,
        fragment := [node C (.node NT.Node 0 (m + 2) [.node NT.Element 0 (m + 2) [elementNode t m ncs its]]) hnode].filter
          (!isOptions ·) } := rfl
  rw [e6, e1, e2, e5]
  cases t <;> rfl

/-- The start tag of a regular element with the text of `TagItems` opens an element as
    `Pkg02Markup03.ElementAt` describes it, so that it can have any content and stand at any place of an
    accepted component (`Pkg02Markup03.component_accepted`). -/
theorem opens_of (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i m : Nat} {w : List Nat} {ds : List AttrItem}
    (x : TagAt C.S i w) (hr : RegularTag C.S X i) (h : TagItems C X m (i + 1 + w.length) ds) : Opens C.S X i w m := by
  obtain ⟨its, h1, -⟩ := startTag_ok hX hU h
  exact ⟨x, hr, _, h1⟩

/-! ## The items of a start tag -/

theorem WsRun.self {S : Array Nat} {i c : Nat} (h : S[i]? = some c) (hc : ¬ WhiteSpace c) : WsRun S i i :=
  ⟨Nat.le_refl _, fun k h1 h2 => by omega, fun ⟨d, hd, hw⟩ => by rw [h] at hd; cases hd; exact hc hw⟩

theorem brace_not_white : ¬ WhiteSpace 123 := fun h => by
  have := (Pkg91AnnexBLegacy01.endRanges_iff 123).mpr (.inl h); revert this; decide +kernel

theorem close_not_white : ¬ WhiteSpace 62 := by
  have h : inRanges 62 Pkg00Front01.wsRanges = false := by decide +kernel
  intro hw; rw [(Pkg00Front01.inRanges_iff 62).mpr hw] at h; cases h

theorem slash_not_white : ¬ WhiteSpace 47 := by
  have h : inRanges 47 Pkg00Front01.wsRanges = false := by decide +kernel
  intro hw; rw [(Pkg00Front01.inRanges_iff 47).mpr hw] at h; cases h

theorem ItemText.no_white {i j : Nat} {d : AttrItem} (h : ItemText C X i j d) : WsRun C.S i i := by
  obtain ⟨c, hc, h | h⟩ := h.first
  · subst h; exact WsRun.self hc brace_not_white
  · exact WsRun.self hc h.1

/-- An item of a start tag has its text in it, and the other items follow. -/
theorem TagItems.mem {m p : Nat} {ds : List AttrItem} (h : TagItems C X m p ds) :
    ∀ d ∈ ds, ∃ i j ds', ItemText C X i j d ∧ TagItems C X m j ds' := by
  induction h with
  | done => intro d hd; cases hd
  | comment _ _ _ ih => exact ih
  | item _ h1 h2 ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, _, _, h1, h2⟩
    · exact ih d hd

/-- A text is the text of the items of at most one start tag. -/
theorem TagItems.unique (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {m m' p : Nat} {ds ds' : List AttrItem}
    (h : TagItems C X m p ds) (h' : TagItems C X m' p ds') : m = m' ∧ ds = ds' := by
  obtain ⟨its, h1, h2⟩ := startTag_ok hX hU h
  obtain ⟨its', h3, h4⟩ := startTag_ok hX hU h'
  have := (h1 []).det (h3 [])
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, PNode.node.injEq, true_and, and_true] at this
  obtain ⟨rfl, -, rfl⟩ := this
  have hk : Ok (.node NT.StartTag p m its) := completeL_mem (MatchT.complete reqs_sound (h1 []) rfl) _ (List.mem_singleton.mpr rfl)
  exact ⟨rfl, (h2 hk).symm.trans (h4 hk)⟩

/-- **The attributes of every element of a component** (sec-attributes-syntax): they are the items of the
    text of its start tag, from the end of its tag name `w`, comments left out; at any depth, for every
    accepted source text. -/
theorem element_items (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) :
    ∃ w m, TagAt C.S e.span.start w ∧ TagItems C X m (e.span.start + 1 + w.length) e.attributes := by
  obtain ⟨i, w, m, ht⟩ := element_text hX hU hP h ho
  cases ht.begins
  exact ⟨w, m, ht.tag, ht.items⟩

/-- Every item of every start tag of a component is an item of the text (sec-attributes-syntax). -/
theorem element_item (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {d : AttrItem}
    (hd : d ∈ e.attributes) : ∃ i j, ItemText C X i j d := by
  obtain ⟨w, m, -, h1⟩ := element_items hX hU hP h ho
  obtain ⟨i, j, _, h2, -⟩ := h1.mem d hd
  exact ⟨i, j, h2⟩

/-- **attr.syntax.separator**: where an item ends with a quote or `}` at `j` and another item begins there,
    with no white space between them, the source text is accepted, and its element has both. The first item
    can be any (a quoted value, `{name}`, `{...e}`, `{@attach e}`, a directive); more comments and items can
    stand before and after them (`rest`, and `pre` for the items in front). -/
theorem separator (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {t : Tag} {m i j k : Nat} (ho : OneTag C X t m)
    {d d' : AttrItem} {rest : List AttrItem} (h1 : WsRun C.S t.nameEnd i) (h2 : ItemText C X i j d)
    (_ : C.S[j - 1]? = some 34 ∨ C.S[j - 1]? = some 39 ∨ C.S[j - 1]? = some 125)
    (h3 : ItemText C X j k d') (h4 : TagItems C X m k rest) :
    construct C X = some (componentOf C t m (d :: d' :: rest)) :=
  tag_component hX hU ho (.item h1 h2 (.item h3.no_white h3 h4))

/-- **attr.syntax.separator**, what ends the first attribute: an attribute with a quoted value ends at the
    closing quote, and `{name}` at its `}`, whatever follows. Nothing is asked of the code
    point at `j`, unlike for an attribute with an unquoted value (`ValueEnd`). -/
theorem closed_items {i j : Nat} :
    (∀ {n w u t q cs}, ¬ DirectiveAt C.S i → C.S[i]? ≠ some 123 → i < n → Run NameChar C.S i n → WsRun C.S n w →
      C.S[w]? = some 61 → WsRun C.S (w + 1) u → q ≠ .unquoted → C.S[u]? = some (quoteCp q) →
      Chunks C X (InQuotes C.S (quoteCp q)) (u + 1) t cs → C.S[t]? = some (quoteCp q) → j = t + 1 →
      ItemText C X i j (.attribute (attributeFor C i n j (.chunks q (quotedChunks (u + 1) cs))))) ∧
    (∀ {a b e}, C.S[i]? = some 123 → WsRun C.S (i + 1) a → IdentAt C.S X a b → WsRun C.S b e → C.S[e]? = some 125 → j = e + 1 →
      ItemText C X i j (.attribute (shorthandFor C i a b j))) :=
  ⟨fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => .plain h1 h2 h3 h4 h5 (.value h6 h7 (.quoted h8 h9 h10 h11 h12)),
    fun h1 h2 h3 h4 h5 h6 => .shorthand h1 h2 h3 h4 h5 h6⟩

/-- **attr.syntax.separator**, the other items that end with `}`: a spread attribute and an attachment end at
    their `}`, whatever follows. (A directive with a quoted value ends at the closing quote:
    `directive_value_accepted` with `ValueAt.quoted`, which asks nothing of the code point after the quote.) -/
theorem closed_braces {i j : Nat} :
    (∀ {a b e}, C.S[i]? = some 123 → WsRun C.S (i + 1) a → litAt C.S false [46, 46, 46] a = true → X .expression (a + 3) = some b →
      WsRun C.S b e → C.S[e]? = some 125 → j = e + 1 → ItemText C X i j (.spread (exprOf C (a + 3) b) ⟨i, j⟩)) ∧
    (∀ {a b}, AttachText C.S X i a b j → ItemText C X i j (.attach (exprOf C a b) ⟨i, j⟩)) :=
  ⟨fun h1 h2 h3 h4 h5 h6 h7 => .spread h1 h2 h3 h4 h5 h6 h7, fun h => .attach h⟩

/-- **attr.syntax.comments**: a line comment or a block comment before, between or after attributes, with any
    white space around it, changes nothing: the start tag has the items that it has from the end of the
    comment on. -/
theorem comments {m p i j : Nat} {ds : List AttrItem}
    (h1 : WsRun C.S p i) (h2 : CommentText C.S i j) : TagItems C X m p ds ↔ TagItems C X m j ds := by
  have h47 : NameChar 47 → False := fun h => h.2.1 rfl
  constructor
  · intro h
    cases h with
    | done h3 h4 =>
      cases h1.unique h3
      rcases h4 with h | ⟨-, h⟩
      · rw [h2.first] at h; cases h
      · cases h2 with
        | line _ g => rw [g] at h; cases h
        | block _ g => rw [g] at h; cases h
        | unterminated _ g => rw [g] at h; cases h
    | comment h3 h4 h5 =>
      cases h1.unique h3
      cases h2.unique h4
      exact h5
    | item h3 h4 =>
      cases h1.unique h3
      obtain ⟨c, hc, hn⟩ := h4.first
      rw [h2.first] at hc; cases hc
      rcases hn with h | h
      · cases h
      · exact (h47 h).elim
  · exact fun h => .comment h1 h2 h

/-- **attr.syntax.comments**, for a whole component: a source text with a comment in front of the attributes
    `ds` is accepted, and its element has the attributes `ds`. (`comments` moves the comment to any place
    between them.) -/
theorem comment_component (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {t : Tag} {m i j : Nat} (ho : OneTag C X t m)
    {ds : List AttrItem} (h1 : WsRun C.S t.nameEnd i) (h2 : CommentText C.S i j) (h3 : TagItems C X m j ds) :
    construct C X = some (componentOf C t m ds) := tag_component hX hU ho (.comment h1 h2 h3)

/-! ## Names -/

/-- **attr.syntax.name**: the name of every attribute of a component is `{name}`'s identifier, or the text
    from the beginning of the attribute up to the first white space code point, `/`, `>`, `"`, `'` or `=`
    (`Run NameChar`: every code point before `n` is none of these, and at `n` is one of them or the end). -/
theorem attribute_name (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) :
    (∃ x y, a = shorthandFor C a.span.start x y a.span.stop ∧ IdentAt C.S X x y ∧ C.S[a.span.start]? = some 123) ∨
      ∃ n, a.span.start < n ∧ Run NameChar C.S a.span.start n ∧ a.name = C.str a.span.start n ∧ a.nameSpan = ⟨a.span.start, n⟩ := by
  obtain ⟨i, j, h⟩ := element_item hX hU hP h ho ha
  generalize hd : AttrItem.attribute a = d at h
  cases h with
  | shorthand h1 _ h2 => cases hd; exact .inl ⟨_, _, rfl, h2, h1⟩
  | plain _ _ h1 h2 => cases hd; exact .inr ⟨_, h1, h2, rfl, rfl⟩
  | _ => cases hd

/-- **attr.syntax.name**, acceptance: every non-empty text without white space, `/`, `>`, `"`, `'` and `=`,
    that is no directive and does not begin with `{`, is the name of an attribute when `w`, after it and
    white space, begins no quote and no value: also with `<`, a grave accent, `,` or `{` in it. -/
theorem name_accepted (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i n w : Nat} (hi : i < n)
    (hn : Run NameChar C.S i n) (hd : ¬ DirectiveAt C.S i) (hb : C.S[i]? ≠ some 123) (hw : WsRun C.S n w)
    (h1 : C.S[w]? ≠ some 34) (h2 : C.S[w]? ≠ some 39) (h3 : C.S[w]? ≠ some 61) :
    Pkg91AnnexBLegacy01.ItemAt C X i w (.attribute (attributeFor C i n w .boolean)) :=
  item_ok hX hU (.plain hd hb hi hn hw (.none rfl h1 h2 fun h => absurd h h3))

/-- The code points that the clause names: `<`, the grave accent and `,` are part of a name. -/
theorem name_chars : NameChar 60 ∧ NameChar 96 ∧ NameChar 44 ∧ ¬ NameChar 47 ∧ ¬ NameChar 62 ∧ ¬ NameChar 34 ∧ ¬ NameChar 39 ∧
    ¬ NameChar 61 ∧ ∀ c, WhiteSpace c → ¬ NameChar c := by
  refine ⟨?_, ?_, ?_, fun h => h.2.1 rfl, fun h => h.2.2.1 rfl, fun h => h.2.2.2.1 rfl, fun h => h.2.2.2.2.1 rfl,
    fun h => h.2.2.2.2.2 rfl, fun c hc h => h.1 hc⟩ <;>
    exact (Pkg91AnnexBLegacy01.nameRanges_iff _).mp (by decide +kernel)

/-- **attr.syntax.equals-whitespace**: an attribute can have any white space, or none, between its name and
    `=` (from `n` to `w`) and between `=` and its value (from `w + 1` to `u`): the source text is accepted,
    and the attribute has the name and the value. -/
theorem equals_whitespace (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {t : Tag} {m i n w u j : Nat} (ho : OneTag C X t m)
    {v : AttrValue} {rest : List AttrItem} (h0 : WsRun C.S t.nameEnd i) (hi : i < n) (hn : Run NameChar C.S i n)
    (hd : ¬ DirectiveAt C.S i) (hb : C.S[i]? ≠ some 123) (hw : WsRun C.S n w) (he : C.S[w]? = some 61) (hu : WsRun C.S (w + 1) u)
    (hv : ValueAt C X u j v) (hr : TagItems C X m j rest) :
    construct C X = some (componentOf C t m (.attribute (attributeFor C i n j v) :: rest)) :=
  tag_component hX hU ho (.item h0 (.plain hd hb hi hn hw (.value he hu hv)) hr)

/-- **attr.syntax.equals-whitespace**, for every attribute of a component: its value is what follows the
    white space after the `=` that follows its name and white space; an attribute is boolean only where no
    `=` with a value follows, and then it ends at the end of its name. -/
theorem attribute_value (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) :
    C.S[a.span.start]? = some 123 ∨ ∃ n w j, Run NameChar C.S a.span.start n ∧ WsRun C.S n w ∧ TailAt C X w j a.value ∧
      a.span.stop = attrStop n j a.value := by
  obtain ⟨i, j, h⟩ := element_item hX hU hP h ho ha
  generalize hd : AttrItem.attribute a = d at h
  cases h with
  | shorthand h1 _ h2 => cases hd; exact .inl h1
  | plain _ _ h1 h2 h3 h4 => cases hd; exact .inr ⟨_, _, _, h2, h3, h4, rfl⟩
  | _ => cases hd

/-! ## Directives -/

/-- **attr.syntax.directive-precedence**: an item of a start tag is a directive exactly when it begins with
    a directive prefix (`bind:`, `on:`, `class:`, `style:`, `use:`, `transition:`, `in:`, `out:`,
    `animate:` or `let:`), and then of the kind of this prefix. -/
theorem directive_iff {i j : Nat} {d : AttrItem} (h : ItemText C X i j d) :
    ((∃ D, d = .directive D) ↔ DirectiveAt C.S i) ∧
      ∀ D, d = .directive D → ∃ p ∈ dirTable, litAt C.S false p.1 i = true ∧ D.kind = p.2 := by
  have brace : C.S[i]? = some 123 → ¬ DirectiveAt C.S i := by
    rintro hb ⟨p, hp, hl⟩
    have h0 : 0 < p.1.length := by
      have : dirTable.all (fun p => 0 < p.1.length) = true := by decide +kernel
      simpa using List.all_eq_true.mp this p hp
    have h1 : dirTable.all (fun p => p.1.all fun c => c != 123) = true := by decide +kernel
    have h2 := Pkg02Markup02.litAt_get.mp hl 0 h0
    rw [Nat.add_zero, hb, List.getElem?_eq_getElem h0] at h2
    have := List.all_eq_true.mp (List.all_eq_true.mp h1 p hp) _ (List.getElem_mem h0)
    rw [← Option.some.inj h2] at this; cases this
  cases h with
  | attach h => exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h' => absurd h' (brace h.opened)⟩, fun _ h => by cases h⟩
  | spread h => exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h' => absurd h' (brace h)⟩, fun _ h => by cases h⟩
  | shorthand h => exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h' => absurd h' (brace h)⟩, fun _ h => by cases h⟩
  | directive h1 h2 h3 _ _ => exact ⟨⟨fun _ => ⟨_, h1, h2⟩, fun _ => ⟨_, rfl⟩⟩, fun D hD => by cases hD; exact ⟨_, h1, h2, h3⟩⟩
  | plain h => exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h' => absurd h' h⟩, fun _ h => by cases h⟩

/-- **attr.syntax.directive-precedence**, for every element of a component: each directive begins with a
    prefix of its kind, and no attribute begins with a directive prefix. -/
theorem element_directives (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {d : AttrItem}
    (hd : d ∈ e.attributes) : ∃ i j, ItemText C X i j d ∧ ((∃ D, d = .directive D) ↔ DirectiveAt C.S i) ∧
      ∀ D, d = .directive D → ∃ p ∈ dirTable, litAt C.S false p.1 i = true ∧ D.kind = p.2 := by
  obtain ⟨i, j, h⟩ := element_item hX hU hP h ho hd
  exact ⟨i, j, h, directive_iff h⟩

theorem kind_eq {a b : DirectiveKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **attr.syntax.directive-precedence**, acceptance: a name that begins with a directive prefix is read as a
    directive of its kind, whatever comes after the prefix, unless a quote follows the name (which
    attr.syntax.quote-without-equals forbids). -/
theorem directive_accepted (hX : ExtSound External.mayBeEmpty C.S X) {p : List Nat × DirectiveKind} (hp : p ∈ dirTable)
    {i n w : Nat} (h : litAt C.S false p.1 i = true) (hn : Run NameChar C.S i n) (hw : WsRun C.S n w)
    (h1 : C.S[w]? ≠ some 34) (h2 : C.S[w]? ≠ some 39) :
    ∃ j D, ItemText C X i j (.directive D) ∧ D.kind = p.2 := by
  obtain ⟨j, ts, h3⟩ := directive_total hX hp h hn hw h1 h2 []
  obtain ⟨p', hp', h4, D, h5, ⟨_, h7⟩, h6⟩ := directive_item hX h3
  refine ⟨j, D, .directive hp' h4 h5 h7 h6, ?_⟩
  -- no prefix is the beginning of another one
  have key : dirTable.all (fun a => dirTable.all fun b => !(a.1.isPrefixOf b.1) || a.2 == b.2) = true := by decide +kernel
  have pre : ∀ {a b : List Nat}, litAt C.S false a i = true → litAt C.S false b i = true → a.length ≤ b.length → a.isPrefixOf b = true := by
    intro a b ha hb hl
    rw [List.isPrefixOf_iff_prefix]
    refine ⟨b.drop a.length, List.ext_getElem? fun k => ?_⟩
    by_cases hk : k < a.length
    · rw [List.getElem?_append_left hk, ← Pkg02Markup02.litAt_get.mp ha k hk, Pkg02Markup02.litAt_get.mp hb k (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop, show a.length + (k - a.length) = k by omega]
  have eq : ∀ {a b}, a ∈ dirTable → b ∈ dirTable → a.1.isPrefixOf b.1 = true → a.2 = b.2 := by
    intro a b ha hb hab
    have := List.all_eq_true.mp (List.all_eq_true.mp key a ha) b hb
    rw [hab] at this
    exact kind_eq this
  rw [h5]
  rcases Nat.le_total p.1.length p'.1.length with hl | hl
  · rw [eq hp hp' (pre h h4 hl)]
  · rw [eq hp' hp (pre h4 h hl)]

/-- **attr.syntax.directive-precedence**, for every directive of a component: at its beginning is the prefix of
    its kind, its name and modifiers are the rest of the name, and what follows is its value (`DirText`). -/
theorem element_directive (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {D : Directive}
    (hd : .directive D ∈ e.attributes) :
    ∃ p ∈ dirTable, litAt C.S false p.1 D.span.start = true ∧ D.kind = p.2 ∧ ∃ n j, DirText C X p.1.length D.span.start n j D := by
  obtain ⟨i, j, h⟩ := element_item hX hU hP h ho hd
  generalize hd : AttrItem.directive D = d at h
  cases h with
  | directive h1 h2 h3 h4 _ =>
    cases hd
    rw [h4.span]
    exact ⟨_, h1, h2, h3, _, _, h4⟩
  | _ => cases hd

/-- **attr.syntax.directive-precedence**, the attributes of a component: none of them begins with a directive
    prefix, so that a name with another prefix in front of `:` is that of an attribute (`name_accepted`). -/
theorem attribute_not_directive (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) : ¬ DirectiveAt C.S a.span.start := by
  obtain ⟨i, j, h⟩ := element_item hX hU hP h ho ha
  have hn := (directive_iff h).1
  have hi : a.span.start = i := by
    generalize hd : AttrItem.attribute a = d at h
    cases h with
    | shorthand => cases hd; rfl
    | plain => cases hd; rfl
    | _ => cases hd
  rw [hi]
  intro hd
  obtain ⟨_, hD⟩ := hn.mpr hd
  cases hD

/-- **The value of a directive** (attr.syntax.equals-whitespace, sec-attribute-values), acceptance: a name that
    begins with a directive prefix, any white space, `=`, any white space and a value of the clause are a
    directive with this value, which ends where the value ends. -/
theorem directive_value_accepted (hX : ExtSound External.mayBeEmpty C.S X) {p : List Nat × DirectiveKind} (hp : p ∈ dirTable)
    {i n w u j : Nat} {v : AttrValue} (h : litAt C.S false p.1 i = true) (hn : Run NameChar C.S i n) (hw : WsRun C.S n w)
    (he : C.S[w]? = some 61) (hu : WsRun C.S (w + 1) u) (hv : ValueAt C X u j v) :
    ∃ D, ItemText C X i j (.directive D) ∧ D.kind = p.2 ∧ D.value = some v ∧ D.span = ⟨i, j⟩ := by
  obtain ⟨j', D, h1, h2⟩ := directive_accepted hX hp h hn hw (by simp [he]) (by simp [he])
  have h3 : j' = j ∧ D.value = some v ∧ D.span = ⟨i, if D.value.isSome then j' else n⟩ := by
    generalize hd : AttrItem.directive D = d at h1
    cases h1 with
    | directive _ _ _ h4 _ =>
      cases hd
      obtain rfl := h4.text.unique hn
      have h5 := h4.value
      refine (and_assoc.mp ⟨?_, h4.span⟩)
      generalize D.value = o at h5
      cases h5 with
      | value g1 _ g3 g4 =>
        cases g1.unique hw
        cases g3.unique hu
        obtain ⟨rfl, rfl⟩ := g4.unique hX hv
        exact ⟨rfl, rfl⟩
      | none g1 _ _ _ g2 =>
        cases g1.unique hw
        exact absurd hv (g2 he _ _ _ hu)
    | _ => cases hd
  obtain ⟨rfl, h4, h5⟩ := h3
  rw [h4] at h5
  exact ⟨D, h1, h2, h4, h5⟩

/-! ## Shorthand and spread -/

/-- An attribute value without the mark of a shorthand, which no rule of the static or dynamic semantics
    reads. -/
def unmark : AttrValue → AttrValue
  | .expression e _ sp => .expression e false sp
  | v => v

/-- The functions of the models that read a value do not see the mark: the chunks and the expression of a value
    are the same without it, and so is whether it is boolean. -/
theorem unmark_reads (v : AttrValue) : (unmark v).chunkList = v.chunkList ∧ (unmark v).singleExpression? = v.singleExpression? ∧
    (unmark v = .boolean ↔ v = .boolean) := by
  cases v <;> simp [unmark, AttrValue.chunkList, AttrValue.singleExpression?]

/-- An attribute up to its positions and the mark of a shorthand. -/
def meaning (a : Attribute) : AttrItem := eItem (.attribute { a with value := unmark a.value })

/-- **attr.syntax.shorthand**: `{name}` is equivalent to `name={name}`. Let `{name}` be at `i` of one source
    text, with any white space inside the braces, and let another one (or another place of the same one) have
    an attribute with the same identifier as its name and, after `=`, with the same identifier alone in
    braces. Both are attributes of their start tags, with the same name and the same expression value; only
    the positions and the mark of the shorthand differ. -/
theorem shorthand {C' : Ctx} {X' : Ext} (hX : ExtSound External.mayBeEmpty C.S X)
    (hX' : ExtSound External.mayBeEmpty C'.S X')
    {i a b e : Nat} (h1 : C.S[i]? = some 123) (h2 : WsRun C.S (i + 1) a) (h3 : IdentAt C.S X a b) (h4 : WsRun C.S b e)
    (h5 : C.S[e]? = some 125)
    {i' n w u x y p : Nat} (g0 : i' < n) (g1 : Run NameChar C'.S i' n) (g2 : ¬ DirectiveAt C'.S i') (g3 : C'.S[i']? ≠ some 123)
    (g4 : WsRun C'.S n w) (g5 : C'.S[w]? = some 61) (g6 : WsRun C'.S (w + 1) u) (g7 : Braced C'.S X' u x y p) (g8 : ValueEnd C'.S p)
    (hn : slice C'.S i' n = slice C.S a b) (hv : slice C'.S x y = slice C.S a b) :
    ∃ A A', ItemText C X i (e + 1) (.attribute A) ∧ ItemText C' X' i' p (.attribute A') ∧ A.name = C.str a b ∧
      meaning A = meaning A' := by
  have hne : C'.S[u]? ≠ some 34 ∧ C'.S[u]? ≠ some 39 := by simp [g7.opened]
  have hval := ValueAt.unquoted (C := C') (X := X') hne.1 hne.2 (Braced.lt hX' g7) (.expression g7 .nil) g8
  refine ⟨_, _, .shorthand h1 h2 h3 h4 h5 rfl, .plain g2 g3 g0 g1 g4 (.value g5 g6 hval), rfl, ?_⟩
  have hab : a ≤ b := by
    obtain ⟨us, h⟩ := ident_ok h3
    exact (matchT_strip (h [])).le hX rfl
  have hb : b ≤ C.S.size := by have := lt_size h5; have := h4.1; omega
  obtain ⟨hxy, hy, -⟩ := hX' _ _ _ g7.expression
  have ht : T C.S C'.S (exprLeaf a b) (exprLeaf x y) := ⟨hv.symm, hab, hxy, hb, hy⟩
  have he : eJs (exprOf C a b) = eJs (exprOf C' x y) := ht.js .expression
  have hs : C.str a b = C'.str i' n := (congrArg cpsToString hn).symm
  simp only [meaning, shorthandFor, attributeFor, bareValue, unmark, eItem, eValue, he, hs]

/-- **attr.syntax.shorthand** and **attr.syntax.spread**, acceptance: `{name}` and `{...expression}`, with any
    white space after `{` and before `}`, are an attribute and a spread attribute of the accepted element. -/
theorem braces_accepted (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {t : Tag} {m i a : Nat} (ho : OneTag C X t m)
    {rest : List AttrItem} (h0 : WsRun C.S t.nameEnd i) (h1 : C.S[i]? = some 123) (h2 : WsRun C.S (i + 1) a) :
    (∀ {b e}, IdentAt C.S X a b → WsRun C.S b e → C.S[e]? = some 125 → TagItems C X m (e + 1) rest →
      construct C X = some (componentOf C t m (.attribute (shorthandFor C i a b (e + 1)) :: rest))) ∧
    (∀ {b e}, litAt C.S false [46, 46, 46] a = true → X .expression (a + 3) = some b → WsRun C.S b e → C.S[e]? = some 125 →
      TagItems C X m (e + 1) rest →
      construct C X = some (componentOf C t m (.spread (exprOf C (a + 3) b) ⟨i, e + 1⟩ :: rest))) :=
  ⟨fun h3 h4 h5 h6 => tag_component hX hU ho (.item h0 (.shorthand h1 h2 h3 h4 h5 rfl) h6),
    fun h3 h4 h5 h6 h7 => tag_component hX hU ho (.item h0 (.spread h1 h2 h3 h4 h5 h6 rfl) h7)⟩

/-- **attr.syntax.spread**: where `{...expression}` stands in a start tag, the item is the spread attribute of
    the expression after the `...`, and nothing else; and every spread attribute of a component is such a
    text. -/
theorem spread_iff {i j : Nat} {d : AttrItem}
    (h : ItemText C X i j d) : (∃ e sp, d = .spread e sp) ↔
      ∃ a b z, C.S[i]? = some 123 ∧ WsRun C.S (i + 1) a ∧ litAt C.S false [46, 46, 46] a = true ∧
        X .expression (a + 3) = some b ∧ WsRun C.S b z ∧ C.S[z]? = some 125 ∧ j = z + 1 ∧ d = .spread (exprOf C (a + 3) b) ⟨i, j⟩ := by
  constructor
  · rintro ⟨e, sp, rfl⟩
    cases h with
    | spread h1 h2 h3 h4 h5 h6 h7 => exact ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  · rintro ⟨a, b, z, -, -, -, -, -, -, -, rfl⟩; exact ⟨_, _, rfl⟩

theorem spread_only (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i a b z j : Nat} {d : AttrItem}
    (h1 : C.S[i]? = some 123) (h2 : WsRun C.S (i + 1) a) (h3 : litAt C.S false [46, 46, 46] a = true)
    (h4 : X .expression (a + 3) = some b) (h5 : WsRun C.S b z) (h6 : C.S[z]? = some 125) (h : ItemText C X i j d) :
    j = z + 1 ∧ d = .spread (exprOf C (a + 3) b) ⟨i, z + 1⟩ :=
  h.unique hX hU (.spread h1 h2 h3 h4 h5 h6 rfl)

/-! ## Values -/

theorem quote_not_brace (q : Quote) : quoteCp q ≠ 123 := by cases q <;> decide

/-- **Where the text of a value is and where its expressions are** (attr.value.expression): every position of
    a value is text, or is in the braces of one of its expression chunks. -/
theorem Chunks.cover {Q : Nat → Prop} {a b : Nat} {cs : List Chunk} (h : Chunks C X Q a b cs) :
    ∀ k, a ≤ k → k < b → Q k ∨ ∃ s x y p, .expression (exprOf C x y) ⟨s, p⟩ ∈ cs ∧ Braced C.S X s x y p ∧ s ≤ k ∧ k < p := by
  induction h with
  | nil => intro k h1 h2; omega
  | @text a t b cs h1 h2 _ _ ih =>
    intro k h3 h4
    by_cases hk : k < t
    · exact .inl (h2 k h3 hk)
    · exact (ih k (by omega) h4).imp id fun ⟨s, x, y, p, g1, g⟩ => ⟨s, x, y, p, List.mem_cons_of_mem _ g1, g⟩
  | @expression a x y p b cs h1 _ ih =>
    intro k h3 h4
    by_cases hk : k < p
    · exact .inr ⟨a, x, y, p, List.mem_cons_self, h1, h3, hk⟩
    · exact (ih k (by omega) h4).imp id fun ⟨s, x, y, p, g1, g⟩ => ⟨s, x, y, p, List.mem_cons_of_mem _ g1, g⟩

theorem chunks_bare (cs : List Chunk) : (bareValue cs).chunkList = cs := by
  unfold bareValue
  split
  · rfl
  · rfl

theorem chunks_quoted {a : Nat} {cs : List Chunk} {c : Chunk} (h : c ∈ cs) : c ∈ quotedChunks a cs := by
  unfold quotedChunks
  split
  · rename_i he; rw [List.isEmpty_iff.mp he] at h; cases h
  · exact h

/-- **attr.value.quoted**: a value that begins with a quote ends right after the next occurrence of the same
    quote outside an expression chunk: `t` holds the quote, and every other place of the quote between them
    is in the braces of an expression chunk of the value. -/
theorem quoted_value (hX : ExtSound External.mayBeEmpty C.S X) {q : Quote} (hq : q ≠ .unquoted) {u j : Nat} {v : AttrValue} (h : ValueAt C X u j v)
    (h0 : C.S[u]? = some (quoteCp q)) :
    ∃ t cs, v = .chunks q cs ∧ j = t + 1 ∧ u < t ∧ C.S[t]? = some (quoteCp q) ∧
      ∀ k, u < k → k < t → C.S[k]? = some (quoteCp q) →
        ∃ s x y p, .expression (exprOf C x y) ⟨s, p⟩ ∈ cs ∧ Braced C.S X s x y p ∧ s ≤ k ∧ k < p := by
  cases h with
  | slash h1 => rw [h0] at h1; cases q <;> cases h1
  | unquoted h1 h2 =>
    cases q with
    | unquoted => exact absurd rfl hq
    | double => exact absurd h0 h1
    | single => exact absurd h0 h2
  | @quoted q' t cs hq' h1 h2 h3 h4 =>
    have : q = q' := by
      rw [h0] at h1
      cases q <;> cases q' <;> first | rfl | exact absurd rfl hq | exact absurd rfl hq' | cases h1
    subst this
    have hut : u < t := by
      rcases Nat.lt_or_ge u t with h | h
      · exact h
      · cases h2 with
        | nil => omega
        | text g _ g2 g3 => have := g3.le hX; omega
        | expression g1 g2 => have := g2.le hX; have := Braced.lt hX g1; omega
    refine ⟨t, _, rfl, h4, hut, h3, fun k g1 g2 g3 => ?_⟩
    rcases h2.cover k (by omega) g2 with ⟨c, hc, hn, -⟩ | ⟨s, x, y, p, g4, g5⟩
    · rw [g3] at hc; cases hc; exact absurd rfl hn
    · exact ⟨s, x, y, p, chunks_quoted g4, g5⟩

/-- **attr.value.quoted**, acceptance: any text without `{` and without the quote stands between two quotes:
    white space, line feeds, `<`, `>`, `=` and the other quote included. Its value is a single text chunk. -/
theorem quoted_text {q : Quote} (hq : q ≠ .unquoted) {u t : Nat} (hut : u + 1 < t) (h0 : C.S[u]? = some (quoteCp q))
    (h1 : ∀ k, u < k → k < t → ∃ c, C.S[k]? = some c ∧ c ≠ quoteCp q ∧ c ≠ 123) (h2 : C.S[t]? = some (quoteCp q)) :
    ValueAt C X u (t + 1) (.chunks q [.text (C.str (u + 1) t) (C.decoded true (u + 1) t) ⟨u + 1, t⟩]) :=
  .quoted hq h0 (.text hut (fun k h3 h4 => h1 k (by omega) h4) (.inl rfl) .nil) h2 rfl

/-- **attr.value.unquoted**: a value that does not begin with a quote, and is not the `/` of `=/>`, ends in
    front of the first white space, `"`, `'`, `=`, `<`, `>`, grave accent or `/>` outside an expression chunk
    (`ValueEnd`), or at the end of the source text. -/
theorem unquoted_value {u j : Nat} {v : AttrValue} (h : ValueAt C X u j v) (h1 : C.S[u]? ≠ some 34) (h2 : C.S[u]? ≠ some 39)
    (h3 : ¬ (C.S[u]? = some 47 ∧ C.S[u + 1]? = some 62)) :
    u < j ∧ ValueEnd C.S j ∧ ∀ k, u ≤ k → k < j → ValueEnd C.S k →
      ∃ s x y p, .expression (exprOf C x y) ⟨s, p⟩ ∈ v.chunkList ∧ Braced C.S X s x y p ∧ s ≤ k ∧ k < p := by
  cases h with
  | slash g1 g2 => exact absurd ⟨g1, g2⟩ h3
  | @quoted q _ _ hq g1 =>
    cases q with
    | unquoted => exact absurd rfl hq
    | double => exact absurd g1 h1
    | single => exact absurd g1 h2
  | unquoted _ _ g1 g2 g3 =>
    refine ⟨g1, g3, fun k g4 g5 g6 => ?_⟩
    rw [chunks_bare]
    rcases g2.cover k g4 g5 with ⟨c, _, _, hn⟩ | h
    · exact absurd g6 hn
    · exact h

/-- **attr.value.unquoted**, acceptance: any non-empty text without `{` and the ends of an unquoted value is
    an unquoted value, a single text chunk: also with `/`, `,` or `}` in it. -/
theorem unquoted_text {u j : Nat} (huj : u < j) (h1 : ∀ k, u ≤ k → k < j → Bare C.S k) (h2 : ValueEnd C.S j) :
    ValueAt C X u j (.chunks .unquoted [.text (C.str u j) (C.decoded true u j) ⟨u, j⟩]) := by
  have h0 : ∀ c, c = 34 ∨ c = 39 → C.S[u]? ≠ some c := by
    intro c hc h
    obtain ⟨d, hd, -, hn⟩ := h1 u (Nat.le_refl _) huj
    exact hn (.inr (.inr ⟨c, h, by rcases hc with rfl | rfl <;> simp⟩))
  exact .unquoted (h0 34 (.inl rfl)) (h0 39 (.inr rfl)) huj (.text huj h1 (.inl rfl) .nil) h2

/-- **attr.value.slash**: where the value is asked for in front of `/>`, it is the text `/`, and it ends in
    front of the `>`. -/
theorem slash_value {u j : Nat} {v : AttrValue} (h1 : C.S[u]? = some 47) (h2 : C.S[u + 1]? = some 62) (h : ValueAt C X u j v) :
    j = u + 1 ∧ v = .chunks .unquoted [.text "/" "/" ⟨u, u + 1⟩] := by
  cases h with
  | slash _ _ h => subst h; exact ⟨rfl, rfl⟩
  | @quoted q _ _ hq g1 => rw [h1] at g1; cases q <;> cases g1
  | unquoted _ _ g1 g2 _ =>
    cases g2 with
    | nil => omega
    | text g3 g4 _ _ => exact (g4 u (Nat.le_refl _) g3).elim fun _ h => absurd (.inr (.inl ⟨h1, h2⟩)) h.2.2
    | expression g _ => have := g.opened; rw [h1] at this; cases this

/-- Where a `>` stands after an item, the start tag ends. -/
theorem TagItems.at_close {m p : Nat} {ds : List AttrItem} (h : TagItems C X m p ds) (h6 : C.S[p]? = some 62) : m = p := by
  have white : ∀ {k}, WsRun C.S p k → p = k := fun h => (WsRun.self h6 close_not_white).unique h
  cases h with
  | done g _ => exact (white g).symm
  | comment g g' => cases white g; have := g'.first; rw [h6] at this; cases this
  | item g g' =>
    cases white g
    obtain ⟨c, hc, hn⟩ := g'.first
    rw [h6] at hc; cases hc
    rcases hn with hn | hn
    · cases hn
    · exact absurd rfl hn.2.2.1

/-- **attr.value.slash**, for every element of a component: an attribute `name=/>`, with any white space
    around the `=`, has the text `/` as its value, the start tag ends at this `>`, and the element is not
    self-closing. -/
theorem slash_element (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) {n w u : Nat} (hb : C.S[a.span.start]? ≠ some 123) (h1 : Run NameChar C.S a.span.start n)
    (h2 : WsRun C.S n w) (h3 : C.S[w]? = some 61) (h4 : WsRun C.S (w + 1) u) (h5 : C.S[u]? = some 47) (h6 : C.S[u + 1]? = some 62) :
    a.value = .chunks .unquoted [.text "/" "/" ⟨u, u + 1⟩] ∧ e.ending ≠ .selfClosing ∧
      ∃ v, TagAt C.S e.span.start v ∧ TagItems C X (u + 1) (e.span.start + 1 + v.length) e.attributes := by
  obtain ⟨i, v, m, ht⟩ := element_text hX hU hP h ho
  obtain ⟨i', j, ds', h7, h8⟩ := ht.items.mem _ ha
  generalize hd : AttrItem.attribute a = d at h7
  cases h7 with
  | shorthand g => cases hd; exact absurd g hb
  | plain _ _ _ g1 g2 g3 =>
    cases hd
    cases h1.unique g1
    cases h2.unique g2
    cases g3 with
    | none hj _ _ g => exact absurd (.slash h5 h6 rfl) (g h3 u _ _ h4)
    | value _ g4 g5 =>
      cases h4.unique g4
      obtain ⟨rfl, hv⟩ := slash_value h5 h6 g5
      have hm : m = u + 1 := h8.at_close h6
      subst hm
      cases ht.begins
      refine ⟨hv, fun hs => ?_, v, ht.tag, ht.items⟩
      have := ht.slash.mp hs
      rw [h6] at this; cases this
  | _ => cases hd

/-- **attr.value.slash**, for a directive `prefix:name=/>` of any element of a component: its value is the text
    `/`, the start tag ends at this `>`, and the element is not self-closing. -/
theorem slash_directive (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {D : Directive}
    (hD : .directive D ∈ e.attributes) {n w u : Nat} (h1 : Run NameChar C.S D.span.start n)
    (h2 : WsRun C.S n w) (h3 : C.S[w]? = some 61) (h4 : WsRun C.S (w + 1) u) (h5 : C.S[u]? = some 47) (h6 : C.S[u + 1]? = some 62) :
    D.value = some (.chunks .unquoted [.text "/" "/" ⟨u, u + 1⟩]) ∧ e.ending ≠ .selfClosing ∧
      ∃ v, TagAt C.S e.span.start v ∧ TagItems C X (u + 1) (e.span.start + 1 + v.length) e.attributes := by
  obtain ⟨i, v, m, ht⟩ := element_text hX hU hP h ho
  obtain ⟨i', j, ds', h7, h8⟩ := ht.items.mem _ hD
  generalize hd : AttrItem.directive D = d at h7
  cases h7 with
  | directive g0 g1 _ g3 _ =>
    cases hd
    have hs := g3.span
    rw [hs] at h1
    cases h1.unique g3.text
    have h9 := g3.value
    have key : j = u + 1 ∧ D.value = some (.chunks .unquoted [.text "/" "/" ⟨u, u + 1⟩]) := by
      generalize D.value = o at h9
      cases h9 with
      | value k1 _ k3 k4 =>
        cases h2.unique k1
        cases h4.unique k3
        obtain ⟨rfl, rfl⟩ := slash_value h5 h6 k4
        exact ⟨rfl, rfl⟩
      | none k1 _ _ _ k2 =>
        cases h2.unique k1
        exact absurd (.slash h5 h6 rfl) (k2 h3 u _ _ h4)
    obtain ⟨rfl, hv⟩ := key
    obtain rfl := h8.at_close h6
    cases ht.begins
    refine ⟨hv, fun hs => ?_, v, ht.tag, ht.items⟩
    have := ht.slash.mp hs
    rw [h6] at this; cases this
  | _ => cases hd

/-- **attr.value.slash**, acceptance: a start tag that ends with `name=/>` is a start tag with this attribute
    that ends at the `>`; with `component_accepted` of 02-markup-03, `<input a=/>` and `<p a=/>text</p>` are
    components. -/
theorem slash_accepted (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {i p k n w u : Nat} {v : List Nat} (x : TagAt C.S i v)
    (hr : RegularTag C.S X i) (hp : p = i + 1 + v.length) (h0 : WsRun C.S p k) (hk : k < n) (h1 : Run NameChar C.S k n)
    (hd : ¬ DirectiveAt C.S k) (hb : C.S[k]? ≠ some 123) (h2 : WsRun C.S n w) (h3 : C.S[w]? = some 61) (h4 : WsRun C.S (w + 1) u)
    (h5 : C.S[u]? = some 47) (h6 : C.S[u + 1]? = some 62) : Opens C.S X i v (u + 1) := by
  subst hp
  exact opens_of hX hU x hr (.item h0 (.plain hd hb hk h1 h2 (.value h3 h4 (.slash h5 h6 rfl)))
    (.done (WsRun.self h6 close_not_white) (.inl h6)))

/-- **attr.value.expression**: every `{` in a value, quoted or unquoted, that is not inside an expression
    chunk begins one. Its expression is the match of `@Expression` after the `{` and white space, and it
    ends with the `}` that follows this expression and white space: the `}` that matches the `{`, not one
    inside the expression. -/
theorem brace_value {u j : Nat} {v : AttrValue} (h : ValueAt C X u j v) {k : Nat} (h1 : u ≤ k) (h2 : k < j)
    (h3 : C.S[k]? = some 123) :
    ∃ s x y p, .expression (exprOf C x y) ⟨s, p⟩ ∈ v.chunkList ∧ Braced C.S X s x y p ∧ s ≤ k ∧ k < p := by
  cases h with
  | slash g1 g2 g3 =>
    have : k = u := by omega
    subst this; rw [g1] at h3; cases h3
  | @quoted q t cs hq g1 g2 g3 g4 =>
    have hku : k ≠ u := by rintro rfl; rw [g1] at h3; exact quote_not_brace q (Option.some.inj h3)
    have hkt : k ≠ t := by rintro rfl; rw [g3] at h3; exact quote_not_brace q (Option.some.inj h3)
    rcases g2.cover k (by omega) (by omega) with ⟨c, hc, -, hn⟩ | ⟨s, x, y, p, g5, g6⟩
    · rw [h3] at hc; cases hc; exact absurd rfl hn
    · exact ⟨s, x, y, p, chunks_quoted g5, g6⟩
  | unquoted _ _ _ g2 _ =>
    rw [chunks_bare]
    rcases g2.cover k h1 h2 with ⟨c, hc, hn, -⟩ | h
    · rw [h3] at hc; cases hc; exact absurd rfl hn
    · exact h

/-- **attr.value.quoted, attr.value.unquoted, attr.value.expression**, for every attribute of a component: a
    value that is not that of a shorthand is one of the clause, and ends the attribute. So the theorems on
    `ValueAt` hold for it. -/
theorem element_value (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) (hb : C.S[a.span.start]? ≠ some 123) (hv : a.value ≠ .boolean) :
    ∃ u, ValueAt C X u a.span.stop a.value := by
  rcases attribute_value hX hU hP h ho ha with h | ⟨n, w, j, -, -, h⟩
  · exact absurd h hb
  · obtain ⟨h, hs⟩ := h
    rw [hs, attrStop_value hv]
    generalize a.value = v at h hv
    cases h with
    | value _ _ h => exact ⟨_, h⟩
    | none => exact absurd rfl hv

/-- **attr.value.quoted, attr.value.unquoted, attr.value.expression**, for every directive of a component: the
    value of a directive is one of the clause, after `=` and any white space, and ends the directive. -/
theorem element_directive_value (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component}
    (h : construct C X = some c) {md : Mode} {e : Element} (ho : Occurs c md (.element e)) {D : Directive}
    (hd : .directive D ∈ e.attributes) {v : AttrValue} (hv : D.value = some v) :
    ∃ n w u, Run NameChar C.S D.span.start n ∧ WsRun C.S n w ∧ C.S[w]? = some 61 ∧ WsRun C.S (w + 1) u ∧
      ValueAt C X u D.span.stop v := by
  obtain ⟨p, -, -, -, n, j, h1⟩ := element_directive hX hU hP h ho hd
  have h2 := h1.value
  have h3 : D.span.stop = j := by rw [h1.span, hv]; rfl
  rw [hv] at h2
  rw [h3]
  cases h2 with
  | value g1 g2 g3 g4 => exact ⟨n, _, _, h1.text, g1, g2, g3, g4⟩

/-! ## The classification of elements -/

section
variable (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok) {c : Component} (h : construct C X = some c)
  {md : Mode} {e : Element} (ho : Occurs c md (.element e))
include hX hU hP h ho

/-- The form of an element is that of the tag name at its beginning (sec-element-classification). -/
theorem element_class {w : List Nat} (x : TagAt C.S e.span.start w) : Class P w e.form := by
  obtain ⟨i, w', m, ht⟩ := element_text hX hU hP h ho
  cases ht.begins
  cases x.unique ht.tag
  exact ht.form

/-- **markup.classify.component-capitalized**: an element of a component, at any depth, whose tag name begins
    with an uppercase letter and otherwise contains only identifier code points and `.` is a component. -/
theorem capitalized {b : Nat} {cs : List Nat} (x : TagAt C.S e.span.start (b :: cs)) (h1 : P.upper b = true)
    (h2 : ∀ d ∈ cs, P.char d ∨ d = 46) : e.form = .component := by
  have hn := IsComponentName.capitalized h1 h2
  have := element_class hX hU hP h ho x
  generalize e.form = f at this
  cases this with
  | component => rfl
  | regular h => exact absurd hn h
  | special h => exact absurd h (name_not_svelte hP hn)

/-- **markup.classify.component-dotted**: an element whose tag name is a path of identifiers separated by `.`
    is a component, whether it begins with an uppercase or a lowercase letter. -/
theorem dotted {b : Nat} {cs rest : List Nat} (x : TagAt C.S e.span.start (b :: (cs ++ rest))) (h1 : P.start b = true)
    (h2 : ∀ d ∈ cs, P.char d) (h3 : rest ≠ []) (h4 : Tails P rest) : e.form = .component := by
  have hn := IsComponentName.dotted h1 h2 h3 h4
  have := element_class hX hU hP h ho x
  generalize e.form = f at this
  cases this with
  | component => rfl
  | regular h => exact absurd hn h
  | special h => exact absurd h (name_not_svelte hP hn)

/-- **markup.classify.regular**: every element whose tag name is neither of the two forms, and does not begin
    with `svelte:`, is a regular element. -/
theorem regular {w : List Nat} (x : TagAt C.S e.span.start w) (h1 : ¬ IsComponentName P w) (h2 : ¬ kSvelte <+: w) :
    e.form = .regular := by
  have := element_class hX hU hP h ho x
  generalize e.form = f at this
  cases this with
  | component h => exact absurd h h1
  | regular => rfl
  | special h => exact absurd h h2

/-- **markup.classify.custom-element**: an element whose tag name begins with an uppercase letter but contains
    a code point that is neither an identifier code point nor `.`, such as `A-b`, is a regular element. -/
theorem custom_element {b d : Nat} {cs : List Nat} (x : TagAt C.S e.span.start (b :: cs)) (h1 : P.upper b = true) (h2 : d ∈ cs)
    (h3 : ¬ P.char d) (h4 : d ≠ 46) : e.form = .regular := by
  have tails : ∀ {rest}, Tails P rest → ∀ d ∈ rest, P.char d ∨ d = 46 := by
    intro rest h
    induction h with
    | nil => simp
    | cons _ h2 _ ih =>
      intro d hd
      simp only [List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | hd | hd
      · exact .inr rfl
      · exact .inl (h2 d hd)
      · exact ih d hd
  refine regular hX hU hP h ho x (fun hn => ?_) (fun hs => ?_)
  · have : P.char d ∨ d = 46 := by
      generalize hv : b :: cs = v at hn
      cases hn with
      | capitalized _ g => cases hv; exact g d h2
      | dotted _ g1 _ g2 =>
        cases hv
        rcases List.mem_append.mp h2 with h2 | h2
        · exact .inl (g1 d h2)
        · exact tails g2 d h2
    exact this.elim h3 h4
  · obtain ⟨r, hr⟩ := hs
    cases hr
    exact absurd ((hP.upper _ h1).2 (by decide)) (by decide)

end

/-- **markup.classify.regular**, "a tag name never refers to a component in scope": the form of an element is
    decided by its tag name. Two elements with the same tag name, of any two components, whatever their
    scripts declare or import and wherever the elements stand, are both components or both regular elements
    or both special elements. -/
theorem class_of_name {C' : Ctx} {X' : Ext} (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X)
    (hX' : ExtSound External.mayBeEmpty C'.S X') (hU' : Unicode P C'.S X') (hP : P.Ok) {c c' : Component}
    (h : construct C X = some c) (h' : construct C' X' = some c') {md md' : Mode} {e e' : Element}
    (ho : Occurs c md (.element e)) (ho' : Occurs c' md' (.element e')) {w : List Nat} (x : TagAt C.S e.span.start w)
    (x' : TagAt C'.S e'.span.start w) :
    (e.form = .component ↔ e'.form = .component) ∧ (e.form = .regular ↔ e'.form = .regular) := by
  have h1 := element_class hX hU hP h ho x
  have h2 := element_class hX' hU' hP h' ho' x'
  generalize e.form = f at h1
  generalize e'.form = f' at h2
  have hs := fun hn : IsComponentName P w => name_not_svelte hP hn
  cases h1 with
  | component g => cases h2 with
    | component => simp
    | regular g' => exact absurd g g'
    | special g' => exact absurd g' (hs g)
  | regular g g1 => cases h2 with
    | component g' => exact absurd g' g
    | regular => simp
    | special g' => exact absurd g' g1
  | special g g1 g2 => cases h2 with
    | component g' => exact absurd g (hs g')
    | regular _ g' => exact absurd g g'
    | special _ g3 g4 => simp [g1, g2, g3, g4]

end SvelteSyntax.Pkg02Markup04
