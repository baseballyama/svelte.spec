/-
  Annex D.8 (SvelteStyle): the abstract DOM that a style sheet applies to, and selector matching on
  it, following Selectors Level 4 (sec-scoped-styles, sec-normative-references-css), with the
  scope requirement `.S` of effective selectors (sec-styling-terms).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Selector

namespace SvelteStyle

/-! ## Strings -/

/-- ASCII lowercase of a string (sec-attributemightmatch, step 1 of TestAttribute). -/
def lower (s : String) : String := s.map Char.toLower

/-- ASCII case-insensitive equality (sec-normative-references-infra; css.analysis.type). -/
def ciEq (a b : String) : Bool := lower a == lower b

/-- The white space code points at which `~=` splits a value (sec-attributemightmatch): those of
    the regular expression `\s` of ECMA-262 that can occur in a document (ASCII white space,
    U+00A0, U+1680, U+2000-U+200A, U+2028, U+2029, U+202F, U+205F, U+3000, U+FEFF). -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0B || c.toNat == 0x0C ||
  c.toNat == 0xA0 || c.toNat == 0x1680 || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) ||
  c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x202F || c.toNat == 0x205F ||
  c.toNat == 0x3000 || c.toNat == 0xFEFF

/-- The strings obtained by splitting `v` at each white space code point (step 3 of TestAttribute,
    sec-attributemightmatch). -/
def wsSplit (v : String) : List String := v.split isWs |>.toList.map (·.toString)

/-- `p` is a prefix of `v`, on code points (step 5 of TestAttribute, sec-attributemightmatch). -/
def isPrefix (p v : String) : Bool := p.toList.isPrefixOf v.toList

/-- `p` is a suffix of `v`, on code points (step 5 of TestAttribute, sec-attributemightmatch). -/
def isSuffix (p v : String) : Bool := p.toList.isSuffixOf v.toList

/-- `p` occurs in `v`, on code points (step 5 of TestAttribute, sec-attributemightmatch). -/
def isInfix (p v : String) : Bool := (List.range (v.length + 1)).any fun i => isPrefix p (String.ofList (v.toList.drop i))

/-- The attributes whose values are compared ASCII case-insensitively in HTML
    (sec-attributemightmatch, step e of RelativeSelectorMightApply). -/
def ciAttributes : List String :=
  ["accept-charset", "autocapitalize", "autocomplete", "behavior", "charset", "crossorigin",
   "decoding", "dir", "direction", "draggable", "enctype", "enterkeyhint", "fetchpriority",
   "formenctype", "formmethod", "formtarget", "hidden", "http-equiv", "inputmode", "kind",
   "loading", "method", "preload", "referrerpolicy", "rel", "rev", "role", "rules", "scope",
   "shape", "spellcheck", "target", "translate", "type", "valign", "wrap"]

/-- Whether an attribute selector compares values case-insensitively: flag `i`, or no flag `s` and
    an attribute of `ciAttributes` (step e of sec-relativeselectormightapply,
    css.analysis.attribute-case). -/
def attrCi (name flags : String) : Bool :=
  flags.contains 'i' || (!flags.contains 's' && ciAttributes.contains (lower name))

/-- The attributes whose values attribute selectors compare ASCII case-insensitively on HTML
    elements in an HTML document, as the HTML Standard lists them ("Case-sensitivity of
    selectors"; sec-normative-references-html). This list differs from `ciAttributes`, the list of
    the analysis (step e of sec-relativeselectormightapply): it has `lang`, `hreflang`, `media`,
    `accept`, `checked`, `disabled` and others that `ciAttributes` lacks, and lacks `role`,
    `hidden`, `autocomplete` and others that `ciAttributes` has. -/
def htmlCiAttributes : List String :=
  ["accept", "accept-charset", "align", "alink", "axis", "bgcolor", "charset", "checked", "clear",
   "codetype", "color", "compact", "declare", "defer", "dir", "direction", "disabled", "enctype",
   "face", "frame", "hreflang", "http-equiv", "lang", "language", "link", "media", "method",
   "multiple", "nohref", "noresize", "noshade", "nowrap", "readonly", "rel", "rev", "rules",
   "scope", "scrolling", "selected", "shape", "target", "text", "type", "valign", "valuetype",
   "vlink"]

/-- Whether an attribute selector compares values case-insensitively in a browser (Selectors
    Level 4 and the HTML Standard, sec-normative-references-css, sec-normative-references-html):
    flag `i`, or no flag `s` and an attribute of `htmlCiAttributes`. -/
def htmlAttrCi (name flags : String) : Bool :=
  flags.contains 'i' || (!flags.contains 's' && htmlCiAttributes.contains (lower name))

/-- Selectors Level 4, attribute selectors: does the value `v` satisfy the matcher `m` with the
    expected value `e`? (`[a~=""]`, `[a^=""]`, `[a$=""]` and `[a*=""]` match nothing.)
    (sec-normative-references-css) -/
def cssAttrTest (m : Matcher) (e v : String) : Bool :=
  match m with
  | .eq => v == e
  | .incl => !e.isEmpty && !e.any isWs && (wsSplit v).contains e
  | .dash => v == e || isPrefix (e ++ "-") v
  | .pre => !e.isEmpty && isPrefix e v
  | .suf => !e.isEmpty && isSuffix e v
  | .sub => !e.isEmpty && isInfix e v

/-! ## Trees and positions -/

/-- An element of the abstract DOM: its local name, its attributes, its source (for an element
    instance of the component, the element of the template it was created for; `none` for every
    other element, sec-styling-terms) and whether it bears the component scope
    (sec-css-scoped-elements). Text nodes do not take part in selector matching and are not
    represented. -/
structure Info (α : Type) where
  tag : String
  attrs : List (String × String)
  src : Option α := none
  bears : Bool := false
deriving Repr, Inhabited

/-- A DOM element with its element children (sec-normative-references-dom). -/
inductive Tree (α : Type) where
  | mk (i : Info α) (kids : List (Tree α))
deriving Repr, Inhabited

/-- The information of a tree's root element (sec-normative-references-dom). -/
def Tree.info {α : Type} : Tree α → Info α
  | .mk i _ => i

/-- The children of a tree's root element (sec-normative-references-dom). -/
def Tree.kids {α : Type} : Tree α → List (Tree α)
  | .mk _ k => k

/-- A level of a position: the parent element, the preceding siblings (nearest first) and the
    following siblings (sec-normative-references-dom). -/
structure Frame (α : Type) where
  i : Info α
  before : List (Tree α)
  after : List (Tree α)
deriving Repr, Inhabited

/-- A position in a document (a zipper): the element and its levels, innermost first; a position
    with no level is the document element (sec-normative-references-dom). -/
structure Pos (α : Type) where
  t : Tree α
  ctx : List (Frame α)
deriving Repr, Inhabited

variable {α : Type}

/-- The element at a position (sec-normative-references-dom). -/
def Pos.info (p : Pos α) : Info α := p.t.info

/-- The path of a position: the index among its siblings at each level, innermost first. Two
    positions of the same document are the same element if and only if their paths are equal
    (sec-normative-references-dom). -/
def Pos.path (p : Pos α) : List Nat := p.ctx.map (·.before.length)

/-- The tree of the parent of an element at a level (sec-normative-references-dom). -/
def Frame.parentTree (f : Frame α) (t : Tree α) : Tree α :=
  .mk f.i (f.before.reverse ++ t :: f.after)

/-- The ancestors of a tree with the given levels, nearest first (sec-normative-references-dom). -/
def ancestorsAux : Tree α → List (Frame α) → List (Pos α)
  | _, [] => []
  | t, f :: rest => ⟨f.parentTree t, rest⟩ :: ancestorsAux (f.parentTree t) rest

/-- The ancestor elements of a position, nearest first (sec-normative-references-dom). -/
def Pos.ancestors (p : Pos α) : List (Pos α) := ancestorsAux p.t p.ctx

/-- The parent element of a position (sec-normative-references-dom). -/
def Pos.parent? (p : Pos α) : Option (Pos α) := p.ancestors.head?

/-- The preceding siblings of the element `t` at the level `f`, nearest first
    (sec-normative-references-dom). -/
def prevAux (t : Tree α) (f : Frame α) (rest : List (Frame α)) :
    List (Tree α) → List (Tree α) → List (Pos α)
  | [], _ => []
  | s :: ss, between => ⟨s, { f with before := ss, after := between.reverse ++ t :: f.after } :: rest⟩ ::
      prevAux t f rest ss (s :: between)

/-- The preceding sibling elements of a position, nearest first (sec-normative-references-dom). -/
def Pos.prevSibs (p : Pos α) : List (Pos α) :=
  match p.ctx with
  | [] => []
  | f :: rest => prevAux p.t f rest f.before []

/-- The following siblings of the element `t` at the level `f`, nearest first
    (sec-normative-references-dom). -/
def nextAux (t : Tree α) (f : Frame α) (rest : List (Frame α)) :
    List (Tree α) → List (Tree α) → List (Pos α)
  | [], _ => []
  | s :: ss, between => ⟨s, { f with before := between ++ t :: f.before, after := ss } :: rest⟩ ::
      nextAux t f rest ss (s :: between)

/-- The following sibling elements of a position, nearest first (sec-normative-references-dom). -/
def Pos.nextSibs (p : Pos α) : List (Pos α) :=
  match p.ctx with
  | [] => []
  | f :: rest => nextAux p.t f rest f.after []

mutual

/-- The positions of a tree and of all its descendants, in document order
    (sec-normative-references-dom). -/
def treePos (ctx : List (Frame α)) : Tree α → List (Pos α)
  | .mk i kids => ⟨.mk i kids, ctx⟩ :: kidsPos i ctx [] kids

/-- The positions of the trees `ks` and their descendants, children of `i`, preceded by
    `before` (sec-normative-references-dom). -/
def kidsPos (i : Info α) (ctx : List (Frame α)) (before : List (Tree α)) :
    List (Tree α) → List (Pos α)
  | [] => []
  | k :: ks => treePos ({ i, before, after := ks } :: ctx) k ++ kidsPos i ctx (k :: before) ks

end

/-- The descendant elements of a position, in document order (sec-normative-references-dom). -/
def Pos.descendants (p : Pos α) : List (Pos α) := (treePos p.ctx p.t).drop 1

/-- The document element of the document of a position (sec-normative-references-dom). -/
def Pos.root (p : Pos α) : Pos α := p.ancestors.getLast?.getD p

/-- All elements of the document of a position, in document order (sec-normative-references-dom). -/
def Pos.all (p : Pos α) : List (Pos α) := treePos [] p.root.t

/-! ## Selector matching -/

/-- The interpretation of the pseudo-classes and pseudo-elements that chapter 17 does not
    interpret (`:hover`, `:nth-child(...)`, `::before`, ...): any predicate on positions. The
    theorems hold for every interpretation (sec-normative-references-css, css.analysis.pseudo). -/
structure Opq (α : Type) where
  pc : String → Option (List Cx) → Pos α → Bool
  pe : String → Option (List Cx) → Pos α → Bool

/-- The interpretation in which every opaque pseudo-class and pseudo-element matches nothing
    (sec-normative-references-css). -/
def Opq.none : Opq α := ⟨fun _ _ _ => false, fun _ _ _ => false⟩

/-- An attribute of an element, by ASCII case-insensitive name (sec-normative-references-dom). -/
def Info.attr? (i : Info α) (n : String) : Option String :=
  (i.attrs.find? fun (k, _) => ciEq k n).map (·.2)

/-- Selectors Level 4 (sec-normative-references-css): a simple selector that is not a
    pseudo-class, a pseudo-element or `.S` matches the element `i`. Type selectors and attribute
    names are compared ASCII case-insensitively and attribute values as `htmlAttrCi` says, as for
    HTML elements in an HTML document (sec-normative-references-html); namespaces are ignored.
    `.S` matches the elements that bear the scope (sec-styling-terms). -/
def basicMatch (i : Info α) : Simple → Bool
  | .type n _ => n == "*" || ciEq n i.tag
  | .id n => i.attr? "id" == some n
  | .cls n => match i.attr? "class" with
    | some v => (wsSplit v).contains n
    | none => false
  | .attr n m v f => match i.attr? n with
    | none => false
    | some w => match m, v with
      | some m, some v =>
        if htmlAttrCi n f then cssAttrTest m (lower v) (lower w) else cssAttrTest m v w
      | _, _ => true
  | .scope => i.bears
  | _ => false

/-- The candidates for the element matched by the relative selector before a relative selector
    with combinator `c` that matches `p` (the subject side): its ancestors, its parent, its
    previous sibling, its preceding siblings. The column combinator `||` relates no elements of
    the model (it relates table cells to columns) (sec-normative-references-css). -/
def combCands (c : Option Comb) (p : Pos α) : List (Pos α) :=
  match c with
  | none | some .desc => p.ancestors
  | some .child => p.ancestors.take 1
  | some .next => p.prevSibs.take 1
  | some .sub => p.prevSibs
  | some .column => []

theorem sizeOf_rels_lt (i : Nat) (rels : List Rel) (cs : List Cx) :
    sizeOf rels < sizeOf ((⟨i, rels⟩ : Cx) :: cs) := by
  simp; omega

theorem sizeOf_sels_lt_of_get {rels : List Rel} {k : Nat} {r : Rel} (h : rels[k]? = some r) :
    sizeOf r.sels < sizeOf rels := by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
  cases r; simp_all; omega

mutual

/-- Does the simple selector `s` match the element at `p`? `:global(...)`, `:is(...)` and
    `:where(...)` match when one of their arguments matches (`:global(...)` is not CSS; its
    meaning is that of its argument, css.global.fn); a bare `:global` matches every element;
    `:not(...)` when none does; `:has(...)` when one of its arguments, as a relative selector
    anchored at `p`, matches some element; `:root` the document element; `:host` nothing (the
    model has no shadow trees); the nesting selector nothing (nested rules are desugared before
    matching, `desugar`). -/
def mS (o : Opq α) (p : Pos α) : Simple → Bool
  | .pc n (some a) =>
    if n == "global" || n == "is" || n == "where" then mAny o p a
    else if n == "not" then !mAny o p a
    else if n == "has" then mHas o p a
    else o.pc n (some a) p
  | .pc n none =>
    if n == "global" then true
    else if n == "root" then p.ctx.isEmpty
    else if n == "host" then false
    else o.pc n none p
  | .pe n a => o.pe n a p
  | .nest => false
  | .nth _ => false
  | .pct _ => false
  | s => basicMatch p.info s
  termination_by s => (sizeOf s, 0)

/-- Does some complex selector of the list match the element at `p` (as subject)?
    (sec-normative-references-css) -/
def mAny (o : Opq α) (p : Pos α) : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs => mRels o (fun _ _ => true) rels rels.length p none || mAny o p cs
  termination_by cs => (sizeOf cs, 0)
  decreasing_by
    · exact Prod.Lex.left _ _ (sizeOf_rels_lt _ _ _)
    · exact Prod.Lex.left _ _ (by simp; omega)

/-- Does some complex selector of the list, as a relative selector anchored at `p`, match some
    element of the document (`:has(...)`)? (sec-normative-references-css) -/
def mHas (o : Opq α) (p : Pos α) : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs =>
    p.all.any (fun q => mRels o (fun _ _ => true) rels rels.length q (some p)) || mHas o p cs
  termination_by cs => (sizeOf cs, 0)
  decreasing_by
    · exact Prod.Lex.left _ _ (sizeOf_rels_lt _ _ _)
    · exact Prod.Lex.left _ _ (by simp; omega)

/-- Do the first `k` relative selectors of `rels` match, the `k`-th (from 1) at `p`? Each relative
    selector `r` matched at a position `q` must also satisfy `req r q` (the scope requirement of
    a semantics, see `matchesWith`). With an anchor `a` (`:has(...)`), the combinator of the
    first relative selector (descendant if none) must relate `a` to the element that it matches
    (sec-normative-references-css, sec-styling-terms). -/
def mRels (o : Opq α) (req : Rel → Pos α → Bool) (rels : List Rel) (k : Nat) (p : Pos α)
    (anchor : Option (Pos α)) : Bool :=
  match k with
  | 0 => true
  | k + 1 =>
    match _h : rels[k]? with
    | none => false
    | some r =>
      mCmp o p r.sels && req r p &&
        (if k = 0 then
          match anchor with
          | none => true
          | some a => (combCands r.comb p).any (fun q => q.path == a.path)
        else (combCands r.comb p).any (fun q => mRels o req rels k q anchor))
  termination_by (sizeOf rels, k)
  decreasing_by
    · exact Prod.Lex.left _ _ (sizeOf_sels_lt_of_get _h)
    · exact Prod.Lex.right _ (by omega)

/-- Does every simple selector of a compound selector match the element at `p`?
    (sec-normative-references-css) -/
def mCmp (o : Opq α) (p : Pos α) : List Simple → Bool
  | [] => true
  | s :: ss => mS o p s && mCmp o p ss
  termination_by ss => (sizeOf ss, 0)

end

/-- A complex selector matches the element at `p`, with the requirement `req` on the element
    matched by each of its relative selectors (sec-normative-references-css, sec-styling-terms). -/
def matchesWith (o : Opq α) (req : Rel → Pos α → Bool) (c : Cx) (p : Pos α) : Bool :=
  mRels o req c.rels c.rels.length p none

/-- A complex selector matches the element at `p` (Selectors Level 4)
    (sec-normative-references-css). -/
def matchCx (o : Opq α) (c : Cx) (p : Pos α) : Bool :=
  matchesWith o (fun _ _ => true) c p

end SvelteStyle
