/-
  Annex D.4 (SvelteSyntax), work package 02-markup-02: where the construction of the abstract syntax
  decodes character references (sec-character-references), for every node, attribute value and
  JavaScript fragment of the abstract syntax of every component that the grammar matches
  (`Build.construct`, which `svelte-model ast` runs).

  `Mode` is how a text is read: decoded as text, decoded as in an attribute value, or not decoded.
  `Occurs c m n` says that the node `n` is somewhere in the component `c`, in a place whose texts are
  read in the mode `m`. `construct_good` gives the data of all of them as functions of the source
  text; the theorems about the requirements are its parts.
-/
import SvelteSyntax.Pkg02Markup02
import SvelteSyntax.Pkg02Markup02Place

namespace SvelteSyntax.Pkg02Markup02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

/-! ## Places -/

/-- How the text of a place is read (sec-character-references): DecodeCharacterReferences(raw, false)
    for the text of a fragment, DecodeCharacterReferences(raw, true) for attribute values and for the
    content of a `textarea` with an expression tag, and no decoding for nested `script` and `style`
    elements. The content of a `textarea` without an expression tag is a mode of its own (`area`):
    the model decodes it as text, and its decoding is implementation-defined (Annex E). -/
inductive Mode where
  | fragment
  | area
  | attribute
  | raw
deriving DecidableEq, Repr

/-- The value of the text `S[a, b)` in a mode (sec-decodecharacterreferences). -/
def Mode.value (C : Ctx) : Mode → Nat → Nat → String
  | .fragment, a, b => cpsToString (decodeCharRefs C.refs false (C.cps a b))
  | .area, a, b => cpsToString (decodeCharRefs C.refs false (C.cps a b))
  | .attribute, a, b => cpsToString (decodeCharRefs C.refs true (C.cps a b))
  | .raw, a, b => C.str a b

/-- Whether a node is an expression tag (sec-expression-tag-syntax). -/
def isExprTag : Node → Bool
  | .expressionTag _ => true
  | _ => false

/-- A nested raw text element (sec-raw-text-elements): a regular element named exactly `script` or
    `style`. -/
def isRawText (e : Element) : Bool := e.form == .regular && (e.name == "script" || e.name == "style")

/-- A `textarea` element (sec-raw-text-elements): a regular element named exactly `textarea`. -/
def isTextarea (e : Element) : Bool := e.form == .regular && e.name == "textarea"

/-- How the texts directly inside a node are read (sec-character-references,
    markup.textarea.decoding). -/
def modeIn : Node → Mode
  | .element e =>
    if isRawText e then .raw
    else if isTextarea e then if e.children.any isExprTag then .attribute else .area
    else .fragment
  | _ => .fragment

/-- The fragments directly inside a node (sec-fragments-syntax, sec-elements-syntax,
    sec-blocks-syntax). -/
def fragmentsOf : Node → List (List Node)
  | .element e => [e.children]
  | .ifBlock b => b.branches.map (·.body) ++ b.alternate.toList
  | .eachBlock b => b.body :: b.fallback.toList
  | .awaitBlock b => b.pending.toList ++ (b.thenClause.map (·.body)).toList ++
      (b.catchClause.map (·.body)).toList
  | .keyBlock b => [b.body]
  | .snippetBlock b => [b.body]
  | _ => []

/-- The nodes of a component with the mode of their place (sec-component-structure,
    sec-tree-construction): those of its template and its `<svelte:options>` elements, and those
    inside another node, at any depth. -/
inductive Occurs (c : Component) : Mode → Node → Prop
  | template {n} : n ∈ c.fragment → Occurs c .fragment n
  | options {e} : e ∈ c.options → Occurs c .fragment (.element e)
  | inside {m p l n} : Occurs c m p → l ∈ fragmentsOf p → n ∈ l → Occurs c (modeIn p) n

/-- The value of an item of a start tag (sec-attributes-syntax), if it has one. -/
def itemValue : AttrItem → Option AttrValue
  | .attribute a => some a.value
  | .directive d => d.value
  | _ => none

/-- The expressions of an attribute value (sec-attribute-values). -/
def valueJs (v : AttrValue) : List Js :=
  v.chunkList.filterMap fun
    | .expression e _ => some e
    | .text .. => none

/-- The JavaScript fragments directly in an item of a start tag (sec-attributes-syntax). -/
def itemJs : AttrItem → List Js
  | .attribute a => valueJs a.value
  | .directive d => (d.value.map valueJs).getD []
  | .spread e _ | .attach e _ => [e]

/-- The JavaScript fragments directly in a node: the expressions of tags, blocks and start tags, the
    patterns, parameters and declarations (sec-grammar-notation-abstract-syntax). -/
def jsOfNode : Node → List Js
  | .text _ | .comment _ => []
  | .expressionTag t => [t.expr]
  | .element e => e.attributes.flatMap itemJs
  | .ifBlock b => b.branches.map (·.test)
  | .eachBlock b => b.expression :: (b.context.toList ++ b.key.toList)
  | .awaitBlock b => b.expression :: ((b.thenClause.bind (·.pattern)).toList ++
      (b.catchClause.bind (·.pattern)).toList)
  | .keyBlock b => [b.expression]
  | .snippetBlock b => [b.parameters]
  | .htmlTag t => [t.expr]
  | .renderTag t => [t.expr]
  | .constTag t => [t.pattern, t.init]
  | .debugTag t => t.expr.toList
  | .declarationTag t => [t.declaration]

/-! ## The data of a place -/

/-- A JavaScript fragment is the source text of its span, not decoded (text.charref.no-other-decoding,
    sec-grammar-notation-abstract-syntax). -/
def IsSlice (C : Ctx) (j : Js) : Prop := j.text = C.str j.span.start j.span.stop

/-- `Runs C m a b cs`: the chunks `cs` are the text `S[a, b)` divided at its expression chunks
    (sec-attribute-values): the texts are the parts between them, from the end of one to the start of
    the next, each read in the mode `m`. -/
inductive Runs (C : Ctx) (m : Mode) : Nat → Nat → List Chunk → Prop
  | text {a b} : a ≤ b → Runs C m a b [.text (C.str a b) (m.value C a b) ⟨a, b⟩]
  | nil {a b} : b ≤ a → Runs C m a b []
  | expression {a b x y e rest} : x ≤ a → Runs C m y b rest →
      Runs C m a b (.expression e ⟨x, y⟩ :: rest)
  | textExpression {a b x y e rest} : a < x → Runs C m y b rest →
      Runs C m a b (.text (C.str a x) (m.value C a x) ⟨a, x⟩ :: .expression e ⟨x, y⟩ :: rest)

/-- The value of an attribute or directive (sec-attribute-values): its chunks divide a part of the
    source text, whose texts are decoded with DecodeCharacterReferences(raw, true); its expressions
    are source text. -/
def ValueOk (C : Ctx) (v : AttrValue) : Prop :=
  (∀ q cs, v = .chunks q cs → ∃ a b, Runs C .attribute a b cs) ∧ ∀ j ∈ valueJs v, IsSlice C j

/-- A chunk of `textarea` content as a node (sec-raw-text-elements). -/
def chunkNode : Chunk → Node
  | .text raw data sp => .text { raw, data, span := sp }
  | .expression e sp => .expressionTag { expr := e, span := sp }

/-- `S[a, b)` is the inside of the value `S[i, j)` written with the quotes `q` (sec-attribute-values):
    for a quoted value the text between the quotes at `i` and at `j - 1`, and otherwise all of it. -/
def ValueAt (S : Array Nat) (i j : Nat) (q : Quote) (a b : Nat) : Prop :=
  match q with
  | .double => a = i + 1 ∧ b + 1 = j ∧ S[i]? = some 34 ∧ S[b]? = some 34
  | .single => a = i + 1 ∧ b + 1 = j ∧ S[i]? = some 39 ∧ S[b]? = some 39
  | .unquoted => a = i ∧ b = j ∧ S[i]? ≠ some 34 ∧ S[i]? ≠ some 39

/-- **Where the value of an attribute is** (sec-attributes-syntax, sec-attribute-values), if it is not
    boolean and not a single expression: the attribute begins with its name, then come `=` with white
    space around it and the value, which ends where the attribute ends; the chunks of the value divide
    the text inside its quotes. -/
def AttrPlace (C : Ctx) (at' : Attribute) : Prop :=
  ∀ q cs, at'.value = .chunks q cs →
    at'.name = C.str at'.span.start at'.nameSpan.stop ∧
    ∃ i a b, EqualsAt C.S at'.nameSpan.stop i ∧ ValueAt C.S i at'.span.stop q a b ∧
      Runs C .attribute a b cs

/-- The data of a node in a place of the mode `m` (sec-text-syntax, sec-comments-syntax,
    sec-attribute-values, sec-raw-text-elements). -/
def NodeData (C : Ctx) (m : Mode) (n : Node) : Prop :=
  (∀ t, n = .text t → t.raw = C.str t.span.start t.span.stop ∧
    t.data = m.value C t.span.start t.span.stop ∧
    (m = .fragment → TextPlace C.S t.span.start t.span.stop)) ∧
  (∀ c, n = .comment c → c.data = C.str (c.span.start + 4) (c.span.stop - 3)) ∧
  (∀ e, n = .element e →
    (∀ it ∈ e.attributes, (∀ v, itemValue it = some v → ValueOk C v) ∧
      ∀ at', it = .attribute at' → AttrPlace C at') ∧
    (isTextarea e = true → e.children = [] ∨ ∃ a b cs,
      AreaPlace C.S a b e.span.stop ∧ Runs C (modeIn n) a b cs ∧ e.children = cs.map chunkNode)) ∧
  ∀ j ∈ jsOfNode n, IsSlice C j

/-- `NodeData` for a node and every node inside it. -/
inductive AllData (C : Ctx) : Mode → Node → Prop
  | mk {m n} : NodeData C m n → (∀ l ∈ fragmentsOf n, ∀ k ∈ l, AllData C (modeIn n) k) → AllData C m n

/-! ## The construction -/

variable {C : Ctx}

theorem jsOf_slice (k : JsKind) (t : PNode) : IsSlice C (C.jsOf k t) := by
  cases k <;> rfl

theorem aveExpr_slice (t : PNode) (h : Ok t) : IsSlice C (aveExpr C t h).1 := by
  unfold aveExpr
  split
  · split
    · exact jsOf_slice _ _
    · rfl
  · rfl

theorem chunksIn_runs (inAttribute : Bool) (a b : Nat) (es : List (Js × Span)) :
    Runs C (if inAttribute then .attribute else .area) a b (chunksIn C inAttribute a b es) := by
  have hv : ∀ x y, C.decoded inAttribute x y =
      (if inAttribute then Mode.attribute else .area).value C x y := by
    intro x y; cases inAttribute <;> rfl
  unfold chunksIn
  simp only [hv]
  generalize (if inAttribute then Mode.attribute else Mode.area) = m
  induction es generalizing a with
  | nil =>
    unfold chunksIn.go
    split
    · exact .text (Nat.le_of_lt (by assumption))
    · exact .nil (by omega)
  | cons e es ih =>
    obtain ⟨e, x, y⟩ := e
    unfold chunksIn.go
    simp only
    split
    · exact .textExpression (by assumption) (ih _)
    · exact .expression (by omega) (ih _)

theorem chunksIn_js {inAttribute : Bool} {a b : Nat} {es : List (Js × Span)} {e : Js} {sp : Span} :
    Chunk.expression e sp ∈ chunksIn C inAttribute a b es ↔ (e, sp) ∈ es := by
  unfold chunksIn
  simp only
  induction es generalizing a with
  | nil => unfold chunksIn.go; split <;> simp
  | cons e' es ih =>
    obtain ⟨e', x, y⟩ := e'
    unfold chunksIn.go
    simp only [List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    split <;> simp

theorem empty_text (m : Mode) (a : Nat) : C.str a a = "" ∧ m.value C a a = "" := by
  have h : C.cps a a = [] := by simp [Ctx.cps]
  have h1 : C.str a a = "" := by unfold Ctx.str; rw [h]; rfl
  refine ⟨h1, ?_⟩
  cases m <;> simp only [Mode.value, h, h1, decodeCharRefs] <;> rfl

theorem empty_runs (m : Mode) (a : Nat) : Runs C m a a [.text "" "" ⟨a, a⟩] := by
  have := Runs.text (C := C) (m := m) (Nat.le_refl a)
  rwa [(empty_text m a).1, (empty_text m a).2] at this

theorem attrValue_ok (t : PNode) (h : Ok t) : ValueOk C (attrValue C t h) := by
  unfold attrValue
  split
  · rename_i n i j cs h
    have hex : ∀ e ∈ ((picks [.nt NT.AttributeValueExpression] cs).map fun c =>
        aveExpr C c.1 (child_ok h c.2.1)), IsSlice C e.1 := by
      intro e he
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
      exact aveExpr_slice _ _
    simp only
    generalize ((picks [.nt NT.AttributeValueExpression] cs).map fun c =>
        aveExpr C c.1 (child_ok h c.2.1)) = exprs at hex
    have hch : ∀ q a b, ValueOk C (.chunks q (chunksIn C true a b exprs)) := by
      intro q a b
      refine ⟨fun q' cs' he => ?_, fun e he => ?_⟩
      · cases he; exact ⟨a, b, chunksIn_runs true a b exprs⟩
      · simp only [valueJs, AttrValue.chunkList, List.mem_filterMap] at he
        obtain ⟨ch, hc, he⟩ := he
        split at he
        · cases he; exact hex _ (chunksIn_js.mp hc)
        · cases he
    have hem : ∀ q a, ValueOk C (.chunks q [.text "" "" ⟨a, a⟩]) := by
      intro q a
      refine ⟨fun q' cs' he => ?_, by simp [valueJs, AttrValue.chunkList]⟩
      cases he; exact ⟨a, a, empty_runs _ a⟩
    have hq : ∀ q : Quote, ValueOk C (if i + 1 + 1 ≥ j + 1 && exprs.isEmpty then
        .chunks q [.text "" "" ⟨i + 1, i + 1⟩]
      else .chunks q (if (chunksIn C true (i + 1) (j - 1) exprs).isEmpty then
        [.text "" "" ⟨i + 1, i + 1⟩] else chunksIn C true (i + 1) (j - 1) exprs)) := by
      intro q
      split
      · exact hem _ _
      · split
        · exact hem _ _
        · exact hch _ _ _
    split
    · exact hq _
    · exact hq _
    · split
      · rename_i e sp
        split
        · refine ⟨fun q' cs' he => (by cases he), fun e' he => ?_⟩
          simp [valueJs, AttrValue.chunkList] at he
          subst he; exact hex _ (List.mem_singleton.mpr rfl)
        · exact hch _ _ _
      · exact hch _ _ _
  · exact ⟨fun q' cs' he => (by cases he), by simp [valueJs, AttrValue.chunkList]⟩

theorem picks_nil {ls : List Label} {cs : Forest} (h : picks ls cs = []) : hasLabel ls cs = false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold picks at h
    simp only at h
    split at h
    · cases h
    · rename_i hc
      have := ih (by simpa using h)
      simp only [hasLabel, List.any_cons, Bool.or_eq_false_iff] at this ⊢
      exact ⟨by simpa using hc, this⟩

/-- The value that is built from an `AttributeValue` is the text inside its quotes
    (sec-attribute-values). -/
theorem attrValue_at {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) (hp : ValuePlace C.S i j cs)
    {q : Quote} {chs : List Chunk} (hv : attrValue C (.node n i j cs) h = .chunks q chs) :
    ∃ a b, ValueAt C.S i j q a b ∧ Runs C .attribute a b chs := by
  unfold attrValue at hv
  simp only at hv
  generalize hx : ((picks [.nt NT.AttributeValueExpression] cs).map fun c =>
      aveExpr C c.1 (child_ok h c.2.1)) = exprs at hv
  have hno : exprs = [] → hasLabel [.nt NT.AttributeValueExpression] cs = false := by
    rintro rfl
    exact picks_nil (List.map_eq_nil_iff.mp hx)
  -- a quoted value
  have key : ∀ c, c = 34 ∨ c = 39 → C.S[i]? = some c →
      ∀ q', (if i + 1 + 1 ≥ j + 1 && exprs.isEmpty then
        AttrValue.chunks q' [.text "" "" ⟨i + 1, i + 1⟩]
      else .chunks q' (if (chunksIn C true (i + 1) (j - 1) exprs).isEmpty then
        [.text "" "" ⟨i + 1, i + 1⟩] else chunksIn C true (i + 1) (j - 1) exprs)) = .chunks q chs →
      q = q' ∧ 1 ≤ j ∧ C.S[j - 1]? = some c ∧ Runs C .attribute (i + 1) (j - 1) chs := by
    intro c hc hi q' hv
    obtain ⟨h1, h2, h3⟩ := hp c hc hi
    split at hv
    · rename_i hh
      simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hh
      have := h3 (hno hh.2)
      omega
    · split at hv
      · rename_i hh
        cases hv
        have he : exprs = [] := by
          cases exprs with
          | nil => rfl
          | cons e es =>
            have := chunksIn_js (C := C) (inAttribute := true) (a := i + 1) (b := j - 1)
              (es := e :: es) (e := e.1) (sp := e.2) |>.mpr (List.mem_cons_self ..)
            rw [List.isEmpty_iff.mp hh] at this
            cases this
        have h4 := h3 (hno he)
        subst he
        have h5 : j - 1 = i + 1 := by
          rcases Nat.lt_or_ge (i + 1) (j - 1) with hl | hl
          · simp [chunksIn, chunksIn.go, hl] at hh
          · omega
        refine ⟨rfl, h1, h2, ?_⟩
        rw [h5]; exact empty_runs _ _
      · cases hv
        exact ⟨rfl, h1, h2, chunksIn_runs true _ _ _⟩
  have fin : ∀ {q chs}, C.S[i]? ≠ some 34 → C.S[i]? ≠ some 39 →
      AttrValue.chunks .unquoted (chunksIn C true i j exprs) = .chunks q chs →
      ∃ a b, ValueAt C.S i j q a b ∧ Runs C .attribute a b chs := by
    intro q chs h1 h2 hv
    cases hv
    exact ⟨i, j, ⟨rfl, rfl, h1, h2⟩, chunksIn_runs true _ _ _⟩
  split at hv
  · rename_i hi
    have hi : C.S[i]? = some 34 := hi
    have hb : (C.at? i == some 34) = true := by simp [Ctx.at?, hi]
    simp only [hb, ite_true] at hv
    obtain ⟨rfl, h1, h2, h3⟩ := key 34 (.inl rfl) hi _ hv
    exact ⟨i + 1, j - 1, ⟨rfl, by omega, hi, h2⟩, h3⟩
  · rename_i hi
    have hi : C.S[i]? = some 39 := hi
    have hb : (C.at? i == some 34) = false := by simp [Ctx.at?, hi]
    simp only [hb, Bool.false_eq_true, ite_false] at hv
    obtain ⟨rfl, h1, h2, h3⟩ := key 39 (.inr rfl) hi _ hv
    exact ⟨i + 1, j - 1, ⟨rfl, by omega, hi, h2⟩, h3⟩
  · rename_i h1 h2
    split at hv
    · split at hv
      · cases hv
      · exact fin h1 h2 hv
    · exact fin h1 h2 hv

theorem optValue_ok {cs : Forest} {h : ∀ c ∈ cs, Ok c} {v : AttrValue}
    (hv : optValue C cs h = some v) : ValueOk C v := by
  unfold optValue at hv
  simp only [Option.map_eq_some_iff] at hv
  obtain ⟨c, -, rfl⟩ := hv
  exact attrValue_ok _ _

theorem directive_ok {t : PNode} {h : Ok t} {d : Directive} (hd : directive C t h = some d) {v}
    (hv : d.value = some v) : ValueOk C v := by
  unfold directive at hd
  split at hd
  · simp only at hd
    repeat' split at hd
    all_goals first
      | (cases hd; simp only at hv; exact optValue_ok hv)
      | (cases hd
         simp only [Option.bind_eq_some_iff] at hv
         obtain ⟨w, -, hv⟩ := hv
         exact optValue_ok hv)
      | cases hd
  · cases hd

/-- What is proved of an item of a start tag (sec-attributes-syntax). -/
def ItemOk (C : Ctx) (it : AttrItem) : Prop :=
  (∀ v, itemValue it = some v → ValueOk C v) ∧ ∀ j ∈ itemJs it, IsSlice C j

theorem itemOk_value {it : AttrItem} {v : AttrValue} (h1 : itemValue it = some v)
    (h2 : itemJs it = valueJs v) (h : ValueOk C v) : ItemOk C it :=
  ⟨fun v' hv => by rw [h1] at hv; cases hv; exact h, by rw [h2]; exact h.2⟩

theorem attrItem_ok {t : PNode} {h : Ok t} {it : AttrItem} (hi : attrItem C t h = some it) :
    ItemOk C it := by
  unfold attrItem at hi
  split at hi
  · split at hi
    · simp only at hi
      split at hi
      · split at hi
        · cases hi
          exact ⟨by simp [itemValue], by simpa [itemJs] using jsOf_slice _ _⟩
        · split at hi
          · cases hi
            exact ⟨by simp [itemValue], by simpa [itemJs] using jsOf_slice _ _⟩
          · split at hi
            · simp only [Option.map_eq_some_iff] at hi
              obtain ⟨d, hd, rfl⟩ := hi
              cases hv : d.value with
              | none => exact ⟨by simp [itemValue, hv], by simp [itemJs, hv]⟩
              | some v => exact itemOk_value (v := v) hv (by simp [itemJs, hv]) (directive_ok hd hv)
            · split at hi
              · split at hi
                · split at hi
                  · cases hi
                    refine itemOk_value rfl rfl ⟨fun q cs he => (by cases he), ?_⟩
                    intro j hj
                    simp [valueJs, AttrValue.chunkList] at hj
                    subst hj; exact jsOf_slice _ _
                  · cases hi
                    refine itemOk_value rfl rfl ?_
                    split
                    · exact attrValue_ok _ _
                    · exact ⟨fun q cs he => (by cases he), by simp [valueJs, AttrValue.chunkList]⟩
                · cases hi
              · cases hi
      · cases hi
    · cases hi
  · cases hi

/-- The attribute that is built from an `Attribute` is where the source text has it
    (sec-attributes-syntax). -/
theorem attrItem_place {t : PNode} {h : Ok t} (ht : Tree (NodeFull C.S) t) {at' : Attribute}
    (hi : attrItem C t h = some (.attribute at')) : AttrPlace C at' := by
  intro q chs hv
  cases ht with
  | ext => simp [attrItem] at hi
  | @node n i j cs hn htc =>
  unfold attrItem at hi
  simp only at hi
  split at hi
  · split at hi
    · rename_i m a b ics hi' heq _
      have hmem := (need h itemAlts (by subst n; decide)).2.1
      rw [heq] at hmem
      have htm := htc _ hmem
      cases htm with
      | node hm hmc =>
      split at hi
      · cases hi
      · split at hi
        · cases hi
        · split at hi
          · simp at hi
          · split at hi
            · rename_i hmA
              split at hi
              · rename_i k xa xb xcs hx heqx _
                have hxm := (need hi' [.nt NT.AttributeShorthand, .nt NT.AttributeName]
                  (by subst m; decide)).2
                rw [heqx] at hxm
                split at hi
                · cases hi; cases hv
                · rename_i hk
                  cases hi
                  rcases hm.2.2.2.1 hmA with ⟨_, _, _, rfl⟩ | ⟨m', ts, rfl⟩ | ⟨m', ts, k', vs, rfl, he⟩
                  · have := hxm.1
                    simp at this
                    exact absurd this.1 hk
                  · have hl : NT.AttributeName ≠ NT.AttributeValue := by decide
                    simp [pick?, PNode.label, hl] at hv
                  · have hq : k = NT.AttributeName ∧ xa = a ∧ xb = m' := by
                      have h1 := hxm.1
                      have h2 := hxm.2
                      simp at h1
                      rcases h1 with h1 | h1
                      · exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
                      · simp [PNode.label, h1.1] at h2
                        exact absurd h2 (by decide)
                    obtain ⟨-, rfl, rfl⟩ := hq
                    have hvp : ValuePlace C.S k' b vs := by
                      have := hmc _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
                      cases this with | node h _ => exact h.2.2.1 rfl
                    have hl : NT.AttributeName ≠ NT.AttributeValue := by decide
                    simp [pick?, PNode.label, hl] at hv
                    obtain ⟨x, y, h1, h2⟩ := attrValue_at _ hvp hv
                    exact ⟨rfl, k', x, y, he, h1, h2⟩
              · cases hi
            · cases hi
    · cases hi
  · cases hi

/-- What is proved of an item of a start tag with its place (sec-attributes-syntax). -/
def ItemFull (C : Ctx) (it : AttrItem) : Prop :=
  ItemOk C it ∧ ∀ at', it = .attribute at' → AttrPlace C at'

theorem startTag_ok {t : PNode} {h : Ok t} (ht : Tree (NodeFull C.S) t) :
    ∀ it ∈ startTag C t h, ItemFull C it := by
  unfold startTag
  split
  · intro it hit
    simp only [List.mem_filterMap] at hit
    obtain ⟨c, -, hc⟩ := hit
    refine ⟨attrItem_ok hc, ?_⟩
    rintro at' rfl
    cases ht with | node _ htc => exact attrItem_place (htc _ c.2.1) hc
  · simp

/-! ## Nodes -/

theorem data_simple {m : Mode} {n : Node} (h1 : ∀ t, n ≠ .text t) (h2 : ∀ c, n ≠ .comment c)
    (h3 : ∀ e, n ≠ .element e) (h4 : ∀ j ∈ jsOfNode n, IsSlice C j) : NodeData C m n :=
  ⟨fun t h => absurd h (h1 t), fun c h => absurd h (h2 c), fun e h => absurd h (h3 e), h4⟩

theorem specialTag_ok {t : PNode} {h : Ok t} {ls : List Label} (hl : ls.contains t.label = true)
    (hls : ls = specialTagAlts) : AllData C .fragment (specialTag C t h) := by
  subst hls
  have mk : ∀ {n : Node}, (∀ t, n ≠ .text t) → (∀ c, n ≠ .comment c) → (∀ e, n ≠ .element e) →
      fragmentsOf n = [] → (∀ j ∈ jsOfNode n, IsSlice C j) → AllData C .fragment n :=
    fun h1 h2 h3 h4 h5 => .mk (data_simple h1 h2 h3 h5) (by rw [h4]; simp)
  unfold specialTag
  split
  · simp only
    repeat' split
    all_goals
      refine mk (by simp) (by simp) (by simp) rfl ?_
      intro j hj
      simp only [jsOfNode, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList,
        Option.map_eq_some_iff] at hj
    · subst hj; exact jsOf_slice _ _
    · subst hj; exact jsOf_slice _ _
    · rcases hj with rfl | rfl <;> exact jsOf_slice _ _
    · subst hj; exact jsOf_slice _ _
    · obtain ⟨_, -, rfl⟩ := hj; exact jsOf_slice _ _
  · simp [PNode.label, specialTagAlts] at hl

theorem cps_eq {l : List Nat} {s : String} (hs : '\uFFFD' ∉ s.toList) :
    cpsToString l = s ↔ l = stringToCps s := by
  constructor
  · intro h
    have h := congrArg String.toList h
    simp only [cpsToString, String.toList_ofList] at h
    have key : ∀ (l : List Nat) (cs : List Char), '\uFFFD' ∉ cs →
        l.map (fun c => if h : c.isValidChar then Char.ofNatAux c h else '\uFFFD') = cs →
        l = cs.map Char.toNat := by
      intro l
      induction l with
      | nil => intro cs _ h; simp at h; subst h; rfl
      | cons c l ih =>
        intro cs hn h
        cases cs with
        | nil => simp at h
        | cons d cs =>
          simp only [List.map_cons, List.cons.injEq] at h ⊢
          refine ⟨?_, ih cs (fun hm => hn (List.mem_cons_of_mem _ hm)) h.2⟩
          have h1 := h.1
          split at h1
          · rw [← h1]; rfl
          · exact absurd (h1 ▸ List.mem_cons_self ..) hn
    exact key l _ hs h
  · rintro rfl
    have : ∀ c ∈ stringToCps s, c.isValidChar := by
      intro c hc
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
      exact d.valid
    have h := cpsToString_ofValid this
    apply String.toList_injective
    have inj : ∀ a b : List Char, a.map Char.toNat = b.map Char.toNat → a = b := by
      intro a
      induction a with
      | nil => intro b h; cases b with
        | nil => rfl
        | cons => cases h
      | cons x a ih => intro b h; cases b with
        | nil => cases h
        | cons y b =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [ih b h.2, Char.toNat_inj.mp h.1]
    exact inj _ _ h

theorem pick_none {ls : List Label} {cs : Forest} (h : hasLabel ls cs = false) : pick? ls cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [hasLabel, List.any_cons, Bool.or_eq_false_iff] at h
    unfold pick?
    rw [dite_eq_right (by simpa using h.1), ih h.2]; rfl

/-- The mode of the content of a `textarea`, from whether it has an expression tag
    (markup.textarea.decoding). -/
def areaMode (hasExpression : Bool) : Mode := if hasExpression then .attribute else .area

theorem textareaContent_ok {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) : ∃ chs,
    Runs C (areaMode ((textareaContent C (.node n i j cs) h).any isExprTag)) i j chs ∧
      textareaContent C (.node n i j cs) h = chs.map chunkNode ∧
      ∀ e sp, .expression e sp ∈ chs → IsSlice C e := by
  unfold textareaContent
  · simp only
    have hex : ∀ e ∈ ((picks [.nt NT.AttributeValueExpression] cs).map fun c =>
        aveExpr C c.1 (child_ok h c.2.1)), IsSlice C e.1 := by
      intro e he
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
      exact aveExpr_slice _ _
    generalize ((picks [.nt NT.AttributeValueExpression] cs).map fun c =>
        aveExpr C c.1 (child_ok h c.2.1)) = exprs at hex
    have key : ∀ f : Chunk → Node, (∀ c, f c = chunkNode c) → ∃ cs,
        Runs C (areaMode (((chunksIn C (!exprs.isEmpty) i j exprs).map f).any isExprTag)) i j cs ∧
        (chunksIn C (!exprs.isEmpty) i j exprs).map f = cs.map chunkNode ∧
        ∀ e sp, .expression e sp ∈ cs → IsSlice C e := by
      intro f hf
      rw [show f = chunkNode from funext hf]
      have hany : ((chunksIn C (!exprs.isEmpty) i j exprs).map chunkNode).any isExprTag =
          !exprs.isEmpty := by
        rw [Bool.eq_iff_iff, List.any_eq_true]
        constructor
        · rintro ⟨n, hn, he⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
          cases c with
          | text => cases he
          | expression e sp =>
            have := chunksIn_js.mp hc
            cases exprs with
            | nil => cases this
            | cons => rfl
        · intro hne
          cases exprs with
          | nil => cases hne
          | cons p es =>
            obtain ⟨e, sp⟩ := p
            exact ⟨_, List.mem_map.mpr ⟨_, chunksIn_js.mpr (List.mem_cons_self ..), rfl⟩, rfl⟩
      rw [hany]
      exact ⟨_, chunksIn_runs _ i j exprs, rfl, fun e sp he => hex _ (chunksIn_js.mp he)⟩
    exact key _ (by intro c; cases c <;> rfl)

theorem runs_text {m : Mode} {a b : Nat} {cs : List Chunk} (h : Runs C m a b cs) {raw data sp}
    (ht : Chunk.text raw data sp ∈ cs) :
    raw = C.str sp.start sp.stop ∧ data = m.value C sp.start sp.stop := by
  induction h with
  | text => simp at ht; obtain ⟨rfl, rfl, rfl⟩ := ht; exact ⟨rfl, rfl⟩
  | nil => cases ht
  | expression _ _ ih =>
    simp at ht; exact ih ht
  | textExpression _ _ ih =>
    simp at ht
    rcases ht with ⟨rfl, rfl, rfl⟩ | ht
    · exact ⟨rfl, rfl⟩
    · exact ih ht

theorem element_ok {e : Element} (ha : ∀ it ∈ e.attributes, ItemFull C it)
    (ht : isTextarea e = true → e.children = [] ∨ ∃ a b cs, AreaPlace C.S a b e.span.stop ∧
      Runs C (areaMode (e.children.any isExprTag)) a b cs ∧ e.children = cs.map chunkNode ∧
        ∀ j sp, .expression j sp ∈ cs → IsSlice C j)
    (hk : isTextarea e = false → ∀ k ∈ e.children,
      AllData C (if isRawText e then .raw else .fragment) k) : AllData C .fragment (.element e) := by
  have hraw : isTextarea e = true → isRawText e = false := by
    intro h
    simp only [isTextarea, Bool.and_eq_true, beq_iff_eq] at h
    simp [isRawText, h.2]
  have hm : isTextarea e = true → modeIn (.element e) = areaMode (e.children.any isExprTag) := by
    intro h
    simp only [modeIn, hraw h, h, Bool.false_eq_true, ite_false, ite_true, areaMode]
  have hm' : isTextarea e = false → modeIn (.element e) = if isRawText e then .raw else .fragment := by
    intro h; simp [modeIn, h]
  refine .mk ⟨by simp, by simp, ?_, ?_⟩ ?_
  · intro e' he
    cases he
    refine ⟨fun it hit => ⟨(ha it hit).1.1, (ha it hit).2⟩, fun h => ?_⟩
    rcases ht h with h' | ⟨a, b, cs, h0, h1, h2, -⟩
    · exact .inl h'
    · exact .inr ⟨a, b, cs, h0, by rw [hm h]; exact h1, h2⟩
  · intro j hj
    simp only [jsOfNode, List.mem_flatMap] at hj
    obtain ⟨it, hit, hj⟩ := hj
    exact (ha it hit).1.2 j hj
  · intro l hl k hkm
    simp only [fragmentsOf, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    cases h : isTextarea e with
    | false => rw [hm' h]; exact hk h k hkm
    | true =>
      rw [hm h]
      rcases ht h with h' | ⟨a, b, cs, -, h1, h2, h3⟩
      · rw [h'] at hkm; cases hkm
      · rw [h2] at hkm
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hkm
        cases c with
        | text raw data sp =>
          refine .mk ⟨?_, by simp [chunkNode], by simp [chunkNode], by simp [chunkNode, jsOfNode]⟩
            (by simp [chunkNode, fragmentsOf])
          intro t ht; cases ht
          have := runs_text h1 hc
          refine ⟨this.1, this.2, fun h => ?_⟩
          unfold areaMode at h; split at h <;> cases h
        | expression j sp =>
          refine .mk (data_simple (by simp [chunkNode]) (by simp [chunkNode]) (by simp [chunkNode]) ?_)
            (by simp [chunkNode, fragmentsOf])
          intro j' hj
          simp only [chunkNode, jsOfNode, List.mem_cons, List.not_mem_nil, or_false] at hj
          subst hj; exact h3 _ _ hc

/-- What is proved of a parse tree node by induction: the results of the functions of the
    construction on it have the data of their places. -/
structure Good (C : Ctx) (t : PNode) (h : Ok t) : Prop where
  start : ∀ it ∈ startTag C t h, ItemFull C it
  nodes : ∀ n ∈ nodes C t h, AllData C .fragment n
  node : t.label = .nt NT.Node ∨ t.label = .nt NT.RegularElementOmittedEnd →
    AllData C .fragment (node C t h)
  inner : nodeAlts.contains t.label = true → AllData C .fragment (inner C t h)
  element : elementAlts.contains t.label = true → AllData C .fragment (.element (element C t h))
  tagged : t.label = .nt NT.SpecialElementTag → ∀ k,
    AllData C .fragment (.element (tagged C t h (.special k)))
  block : blockAlts.contains t.label = true → AllData C .fragment (block C t h)
  elseFragment : ∀ n ∈ elseFragment C t h, AllData C .fragment n
  ifAlternate : (∀ b ∈ (ifAlternate C t h).1, IsSlice C b.test ∧ ∀ n ∈ b.body, AllData C .fragment n) ∧
    ∀ l, (ifAlternate C t h).2 = some l → ∀ n ∈ l, AllData C .fragment n
  awaitRest : t.label = .nt NT.AwaitBlockRest → ∀ e i j, IsSlice C e →
    AllData C .fragment (awaitRest C e i j t h)
  awaitClause : (∀ p, (awaitClause C t h).pattern = some p → IsSlice C p) ∧
    ∀ n ∈ (awaitClause C t h).body, AllData C .fragment n

theorem content_ok {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs))
    (ih : ∀ c (hc : c ∈ cs), Good C c (child_ok h hc)) :
    (hasLabel contentAlts cs = false →
      (∀ a b ts, .node NT.RegularElementTextareaContent a b ts ∈ cs → AreaPlace C.S a b j) →
      content C (.node n i j cs) h = [] ∨ ∃ a b chs, AreaPlace C.S a b j ∧
      Runs C (areaMode ((content C (.node n i j cs) h).any isExprTag)) a b chs ∧
        content C (.node n i j cs) h = chs.map chunkNode ∧
        ∀ e sp, .expression e sp ∈ chs → IsSlice C e) ∧
    (hasLabel textareaLabel cs = false → ∀ k ∈ content C (.node n i j cs) h, AllData C .fragment k) := by
  rw [content.eq_def]
  simp only
  constructor
  · intro hl hp
    rw [pick_none hl]
    simp only
    split
    · rename_i c hm hlc _
      cases c with
      | ext => simp [PNode.label] at hlc
      | node k a b ts =>
        have hk : k = NT.RegularElementTextareaContent := by simpa [PNode.label] using hlc
        subst hk
        obtain ⟨chs, hc⟩ := textareaContent_ok (C := C) (child_ok h hm)
        exact .inr ⟨a, b, chs, hp a b ts hm, hc⟩
    · exact .inl rfl
  · intro hl
    split
    · exact (ih _ (by assumption)).nodes
    · rw [pick_none hl]; simp

theorem form_beq (f : ElementForm) : (f == .regular) = decide (f = .regular) := by
  cases f <;> rfl

theorem pick_first {ls : List Label} {c : PNode} {cs : Forest} (hc : ls.contains c.label = true) {r}
    (h : pick? ls (c :: cs) = some r) : r.1 = c := by
  unfold pick? at h
  rw [dite_eq_left hc] at h
  cases h; rfl

theorem need_first {n i j : Nat} {c : PNode} {cs : Forest} (h : Ok (.node n i j (c :: cs)))
    {ls : List Label} (hr : ls ∈ reqs n) (hc : ls.contains c.label = true) : (need h ls hr).1 = c := by
  unfold need pick
  rw [dite_eq_left hc]

theorem need_mem {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) (ls : List Label)
    (hr : ls ∈ reqs n) : (need h ls hr).1 ∈ cs := (need h ls hr).2.1

theorem need_label {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) (ls : List Label)
    (hr : ls ∈ reqs n) : ls.contains (need h ls hr).1.label = true := (need h ls hr).2.2

/-- An element without content (sec-self-closing-tags, sec-void-elements). -/
theorem empty_ok {e : Element} (ha : ∀ it ∈ e.attributes, ItemFull C it) (hc : e.children = []) :
    AllData C .fragment (.element e) :=
  element_ok ha (fun _ => .inl hc) (by rw [hc]; simp)

/-- The place of the content of a `textarea` in the node of its element (sec-raw-text-elements). -/
theorem area_of {n i j : Nat} {cs : Forest} (hn : NodeFull C.S n i j cs) :
    ∀ a b ts, .node NT.RegularElementTextareaContent a b ts ∈ cs → AreaPlace C.S a b j := by
  intro a b ts hm
  by_cases h : n = NT.RegularElement
  · exact hn.2.2.2.2 h a b ts hm
  · exact (not_mem_label (hn.1.2.1 h) hm).elim

theorem tagged_ok {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) {form : ElementForm}
    (hn : NodeFull C.S n i j cs) (hf : form = .regular → n = NT.RegularElement)
    (hf' : form ≠ .regular → n ≠ NT.RegularElement)
    (ih : ∀ c (hc : c ∈ cs), Good C c (child_ok h hc)) :
    AllData C .fragment (.element (tagged C (.node n i j cs) h form)) := by
  rw [tagged.eq_def]
  simp only
  split
  · rename_i nm st hnm hst
    have startTag_ok := (ih _ st.2.1).start
    split
    · exact empty_ok startTag_ok rfl
    · split
      · exact empty_ok startTag_ok rfl
      · split
        · rename_i hraw
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hraw
          have h1 : ∀ e : Element, e.form = form → e.name = C.textOf nm.1 →
              isTextarea e = false ∧ isRawText e = true := by
            intro e he1 he2
            constructor
            · rcases hraw.2 with hh | hh <;> simp [isTextarea, he2, hh]
            · simp only [isRawText, he1, he2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
              exact hraw
          refine element_ok startTag_ok (fun ht => ?_) (fun _ k hk => ?_)
          · rw [(h1 _ rfl rfl).1] at ht; cases ht
          · rw [(h1 _ rfl rfl).2]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            subst hk
            refine .mk ⟨?_, by simp, by simp, by simp [jsOfNode]⟩ (by simp [fragmentsOf])
            intro t ht; cases ht; exact ⟨rfl, rfl, nofun⟩
        · rename_i hraw
          have hc := content_ok h ih
          have h2 : ∀ e : Element, e.form = form → e.name = C.textOf nm.1 → isRawText e = false := by
            intro e he1 he2
            simp only [isRawText, he1, he2]
            simpa using hraw
          have h3 : ∀ e : Element, e.form = form → e.name = C.textOf nm.1 →
              (isTextarea e = true → hasLabel contentAlts cs = false) ∧
              (isTextarea e = false → hasLabel textareaLabel cs = false) := by
            intro e he1 he2
            by_cases hreg : form = .regular
            · obtain ⟨a, cs', rfl, h4, h5⟩ := hn.1.1 (.inl (hf hreg))
              have hnm := pick_first (by rfl) hnm
              have h6 : C.textOf nm.1 = "textarea" ↔ slice C.S (i + 1) a = textarea := by
                rw [hnm]; exact cps_eq (by decide)
              constructor
              · intro ht
                simp only [isTextarea, he2, Bool.and_eq_true, beq_iff_eq] at ht
                exact h4 (h6.mp ht.2)
              · intro ht
                refine h5 fun hh => ?_
                simp [isTextarea, form_beq, he1, he2, hreg, h6.mpr hh] at ht
            · refine ⟨fun ht => ?_, fun _ => hn.1.2.1 (hf' hreg)⟩
              simp [isTextarea, form_beq, he1, hreg] at ht
          refine element_ok startTag_ok (fun ht => ?_) (fun ht k hk => ?_)
          · exact hc.1 ((h3 _ rfl rfl).1 ht) (area_of hn)
          · rw [h2 _ rfl rfl]
            exact hc.2 ((h3 _ rfl rfl).2 ht) k hk
  · exact empty_ok (by simp [emptyElement]) rfl

theorem simple_ok {n : Node} (h1 : ∀ t, n ≠ .text t) (h2 : ∀ c, n ≠ .comment c)
    (h3 : ∀ e, n ≠ .element e) (h4 : ∀ j ∈ jsOfNode n, IsSlice C j) (hm : modeIn n = .fragment)
    (h5 : ∀ l ∈ fragmentsOf n, ∀ k ∈ l, AllData C .fragment k) : AllData C .fragment n :=
  .mk (data_simple h1 h2 h3 h4) (by rw [hm]; exact h5)

theorem element_good {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs))
    (hn : NodeFull C.S n i j cs) (ih : ∀ c (hc : c ∈ cs), Good C c (child_ok h hc))
    (ih2 : ∀ kn a b kcs (hk : .node kn a b kcs ∈ cs) c (hc : c ∈ kcs),
      Good C c (child_ok (child_ok h hk) hc))
    (hl : elementAlts.contains (.nt n) = true) :
    AllData C .fragment (.element (element C (.node n i j cs) h)) := by
  rw [element.eq_def]
  simp only
  have hc := content_ok h ih
  split
  · rename_i hh
    have := hc.2 (hn.1.2.1 (by rw [hh]; decide))
    exact element_ok (ih _ (need_mem _ _ _)).start (by simp [isTextarea]) (fun _ => by simpa [isRawText] using this)
  · split
    · split
      · split
        · refine (ih2 _ _ _ _ (by assumption) _ (need_mem _ _ _)).tagged ?_ _
          simpa using need_label _ [.nt NT.SpecialElementTag] _
        · exact empty_ok (by simp [emptyElement]) rfl
      · exact empty_ok (by simp [emptyElement]) rfl
    · split
      · rename_i hh
        exact tagged_ok h hn (by simp) (fun _ => by rw [hh]; decide) ih
      · split
        · rename_i hh
          obtain ⟨a, cs', rfl, h4⟩ := hn.1.2.2 hh
          obtain ⟨_, _, hq, h5, -⟩ := hn.1.1 (.inr hh)
          cases hq
          have hlab := hn.1.2.1 (by rw [hh]; decide)
          have hnm : (need h [.nt NT.ElementName] (by subst hh; decide)).1 =
              .node NT.ElementName (i + 1) a [] := need_first h _ rfl
          have ht : ∀ s, '\uFFFD' ∉ s.toList →
              (C.textOf (need h [.nt NT.ElementName] (by subst hh; decide)).1 = s ↔
                slice C.S (i + 1) a = stringToCps s) := by
            intro s hs; rw [hnm]; exact cps_eq hs
          have h7 : ∀ e : Element, e.name =
              C.textOf (need h [.nt NT.ElementName] (by subst hh; decide)).1 → isRawText e = false := by
            intro e he
            rw [Bool.eq_false_iff]
            intro h7
            simp only [isRawText, he, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h7
            apply h4
            rcases h7.2 with h7 | h7
            · rw [(ht _ (by decide)).mp h7]; decide
            · rw [(ht _ (by decide)).mp h7]; decide
          refine element_ok (ih _ (need_mem _ _ _)).start (fun h6 => ?_) (fun _ k hk => ?_)
          · simp only [isTextarea, Bool.and_eq_true, beq_iff_eq] at h6
            exact hc.1 (h5 ((ht _ (by decide)).mp h6.2)) (area_of hn)
          · rw [h7 _ rfl]
            exact hc.2 hlab k hk
        · rename_i h1 h2 h3 h4
          have hh : n = NT.RegularElement := by
            simp [elementAlts] at hl; omega
          exact tagged_ok h hn (fun _ => hh) (fun h => absurd rfl h) ih

theorem good (t : PNode) : ∀ h : Ok t, Tree (NodeFull C.S) t → Good C t h := by
  induction hs : sizeOf t using Nat.strongRecOn generalizing t with
  | _ s ihs =>
  subst hs
  intro h ht
  cases ht with
  | ext =>
    constructor <;> simp_all [startTag, PNode.label, nodeAlts, elementAlts, blockAlts, nodes.eq_def,
      elseFragment.eq_def, ifAlternate.eq_def, awaitClause.eq_def]
  | @node n i j cs hn htc =>
    have ih : ∀ c (hc : c ∈ cs), Good C c (child_ok h hc) := fun c hc =>
      ihs _ (size_child hc) c rfl _ (htc c hc)
    have ih2 : ∀ kn a b kcs (hk : .node kn a b kcs ∈ cs) c (hc : c ∈ kcs),
        Good C c (child_ok (child_ok h hk) hc) := by
      intro kn a b kcs hk c hc
      refine ihs _ (Nat.lt_trans (size_child hc) (size_child hk)) c rfl _ ?_
      cases htc _ hk with
      | node _ h => exact h c hc
    have hel := element_good h hn ih ih2
    refine ⟨startTag_ok (.node hn htc), ?_, ?_, ?_, hel, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nodes.eq_def]
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨⟨⟨c, hc, hq⟩, _⟩, _, rfl⟩ := hx
      refine (ih c hc).node ?_
      simpa using hq
    · intro hl
      rw [node.eq_def]
      simp only
      split
      · exact (ih _ (need_mem _ _ _)).inner (need_label h nodeAlts _)
      · rename_i hh
        refine hel ?_
        have : n = NT.RegularElementOmittedEnd := by simpa [PNode.label, hh] using hl
        subst this; rfl
    · intro hl
      rw [inner.eq_def]
      simp only
      split
      · refine .mk ⟨?_, by simp, by simp, by simp [jsOfNode]⟩ (by simp [fragmentsOf])
        rename_i hh
        intro t ht; cases ht; exact ⟨rfl, rfl, fun _ => hn.2.1 hh⟩
      · split
        · refine .mk ⟨by simp, ?_, by simp, by simp [jsOfNode]⟩ (by simp [fragmentsOf])
          intro t ht; cases ht; rfl
        · split
          · exact simple_ok (by simp) (by simp) (by simp)
              (by simpa [jsOfNode] using jsOf_slice _ _) rfl (by simp [fragmentsOf])
          · split
            · refine (ih _ (need_mem _ _ _)).element ?_
              have hq := need_label h (elementAlts.take 4) (by
                rename_i hh; subst hh; decide)
              simp only [elementAlts] at hq ⊢
              simp at hq ⊢
              rcases hq with h | h | h | h <;> simp [h]
            · split
              · exact specialTag_ok (need_label h specialTagAlts _) rfl
              · split
                · exact (ih _ (need_mem _ _ _)).block (need_label h blockAlts _)
                · exfalso
                  simp [PNode.label, nodeAlts] at hl
                  omega
    · intro hl k
      simp only [PNode.label, Label.nt.injEq] at hl
      exact tagged_ok h hn (by simp) (fun _ => by rw [hl]; decide) ih
    · -- blocks (sec-blocks-syntax)
      intro hl
      have fr : ∀ (h' : [.nt NT.Fragment] ∈ reqs n), ∀ k ∈ Build.nodes C (need h [.nt NT.Fragment] h').1
          (child_ok h (need h [.nt NT.Fragment] h').2.1), AllData C .fragment k :=
        fun h' => (ih _ (need_mem h _ h')).nodes
      rw [block.eq_def]
      simp only
      split
      · split
        · rename_i a hm _ _
          have ha := (ih a hm).ifAlternate
          refine simple_ok (by simp) (by simp) (by simp) ?_ rfl ?_
          · intro j hj
            simp only [jsOfNode, List.map_cons, List.mem_cons, List.mem_map] at hj
            rcases hj with rfl | ⟨b, hb, rfl⟩
            · exact jsOf_slice _ _
            · exact (ha.1 b hb).1
          · intro l hl k hk
            simp only [fragmentsOf, List.map_cons, List.mem_cons, List.mem_map, List.mem_append,
              Option.mem_toList, List.cons_append] at hl
            rcases hl with rfl | ⟨b, hb, rfl⟩ | hl
            · exact fr _ k hk
            · exact (ha.1 b hb).2 k hk
            · exact ha.2 l hl k hk
        · refine simple_ok (by simp) (by simp) (by simp) ?_ rfl ?_
          · intro j hj
            simp only [jsOfNode, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hj
            subst hj; exact jsOf_slice _ _
          · intro l hl k hk
            simp only [fragmentsOf, List.map_cons, List.map_nil, Option.toList_none, List.append_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hl
            subst hl; exact fr _ k hk
      · split
        · refine simple_ok (by simp) (by simp) (by simp) ?_ rfl ?_
          · intro j hj
            simp only [jsOfNode, List.mem_cons, List.mem_append, Option.mem_toList,
              Option.bind_eq_some_iff, Option.map_eq_some_iff] at hj
            rcases hj with rfl | ⟨_, -, _, -, rfl⟩ | ⟨_, -, _, -, rfl⟩ <;> exact jsOf_slice _ _
          · intro l hl k hk
            simp only [fragmentsOf, List.mem_cons, Option.mem_toList] at hl
            rcases hl with rfl | hl
            · exact fr _ k hk
            · split at hl
              · cases hl; exact (ih _ (by assumption)).elseFragment k hk
              · cases hl
        · split
          · exact simple_ok (by simp) (by simp) (by simp) (by simpa [jsOfNode] using jsOf_slice _ _) rfl
              (by simpa [fragmentsOf] using fr _)
          · split
            · exact simple_ok (by simp) (by simp) (by simp) (by simp [jsOfNode, IsSlice, Ctx.js]) rfl
                (by simpa [fragmentsOf] using fr _)
            · split
              · refine (ih _ (need_mem _ _ _)).awaitRest ?_ _ _ _ (jsOf_slice _ _)
                simpa using need_label h [.nt NT.AwaitBlockRest] _
              · exfalso
                simp [PNode.label, blockAlts] at hl
                omega
    · rw [elseFragment.eq_def]
      simp only
      split
      · exact (ih _ (by assumption)).nodes
      · simp
    · -- `{:else if}` and `{:else}` (sec-if-block-syntax)
      rw [ifAlternate.eq_def]
      simp only
      split
      · split
        · rename_i m a b ccs _ _ _ _ _ _ _ _ _
          have i2 := ih2 m a b ccs (by assumption)
          split
          · split
            · rename_i x hx _ _
              have hx' := (i2 x hx).ifAlternate
              refine ⟨?_, hx'.2⟩
              intro br hbr
              simp only [List.mem_cons] at hbr
              rcases hbr with rfl | hbr
              · exact ⟨jsOf_slice _ _, (i2 _ (need_mem _ _ _)).nodes⟩
              · exact hx'.1 br hbr
            · refine ⟨?_, by simp⟩
              intro br hbr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
              subst hbr
              exact ⟨jsOf_slice _ _, (i2 _ (need_mem _ _ _)).nodes⟩
          · refine ⟨by simp, ?_⟩
            intro l hl; cases hl
            exact (ih _ (by assumption)).elseFragment
        · simp
      · simp
    · -- the rest of an await block (sec-await-block-syntax)
      intro hl e a b he
      have hl : n = NT.AwaitBlockRest := by simpa [PNode.label] using hl
      subst hl
      have fr : ∀ h', ∀ k ∈ Build.nodes C (need h [.nt NT.Fragment] h').1
          (child_ok h (need h [.nt NT.Fragment] h').2.1), AllData C .fragment k :=
        fun h' => (ih _ (need_mem h _ h')).nodes
      rw [awaitRest.eq_def]
      simp only [dite_true]
      have inl : ∀ p, ((pick? [.nt NT.AwaitBlockInlineValue] cs).bind fun v =>
          (pick? [.ext .pattern] v.1.children).map (C.jsOf .pattern ·.1)) = some p → IsSlice C p := by
        intro p hp
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
        obtain ⟨_, -, _, -, rfl⟩ := hp
        exact jsOf_slice _ _
      -- a clause: its pattern is source text and its body has the data of a fragment
      let CL : Option AwaitClause → Prop := fun c => ∀ x, c = some x →
        (∀ p, x.pattern = some p → IsSlice C p) ∧ ∀ k ∈ x.body, AllData C .fragment k
      have mk : ∀ (pend : Option (List Node)) (t c : Option AwaitClause),
          (∀ l, pend = some l → ∀ k ∈ l, AllData C .fragment k) → CL t → CL c →
          AllData C .fragment (.awaitBlock ⟨e, pend, t, c, ⟨a, b⟩⟩) := by
        intro pend t c h1 h2 h3
        refine simple_ok (by simp) (by simp) (by simp) ?_ rfl ?_
        · intro j hj
          simp only [jsOfNode, List.mem_cons, List.mem_append, Option.mem_toList,
            Option.bind_eq_some_iff] at hj
          rcases hj with rfl | ⟨x, hx, hp⟩ | ⟨x, hx, hp⟩
          · exact he
          · exact (h2 x hx).1 _ hp
          · exact (h3 x hx).1 _ hp
        · intro l hl k hk
          simp only [fragmentsOf, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hl
          rcases hl with (hl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact h1 l hl k hk
          · exact (h2 x hx).2 k hk
          · exact (h3 x hx).2 k hk
      have op : ∀ sp, CL (some {
          pattern := ((pick? [.nt NT.AwaitBlockInlineValue] cs).bind fun v =>
            (pick? [.ext .pattern] v.1.children).map (C.jsOf .pattern ·.1))
          body := (Build.nodes C (need h [.nt NT.Fragment] (by decide)).1
            (child_ok h (need h [.nt NT.Fragment] (by decide)).2.1))
          inOpeningTag := true
          span := sp }) := by
        intro sp x hx; cases hx; exact ⟨inl, fr _⟩
      split
      · refine mk _ _ _ (by simp) (op _) ?_
        intro x hx
        split at hx
        · cases hx; exact (ih _ (by assumption)).awaitClause
        · cases hx
      · split
        · refine mk _ _ _ (by simp) ?_ (op _)
          intro x hx
          split at hx
          · cases hx; exact (ih _ (by assumption)).awaitClause
          · cases hx
        · refine mk _ _ _ (by intro l hl; cases hl; exact fr _) ?_ ?_
          all_goals
            intro x hx
            split at hx
            · cases hx; exact (ih _ (by assumption)).awaitClause
            · cases hx
    · rw [awaitClause.eq_def]
      simp only
      have hp : ∀ p, ((pick? [.nt NT.AwaitBlockClauseValue] cs).bind fun v =>
          (pick? [.ext .pattern] v.1.children).map (C.jsOf .pattern ·.1)) = some p → IsSlice C p := by
        intro p hp
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
        obtain ⟨_, -, _, -, rfl⟩ := hp
        exact jsOf_slice _ _
      split
      · exact ⟨hp, (ih _ (by assumption)).nodes⟩
      · exact ⟨hp, by simp⟩

/-! ## Components -/

/-- The requirements are met by the abstract syntax of every component that is matched: every node of
    the template and of the `<svelte:options>` elements, at any depth, has the data of its place, and
    the content of a top-level script is source text. -/
theorem component_ok {t : PNode} {h : Ok t} (ht : Tree (NodeFull C.S) t) :
    (∀ n ∈ (component C t h).fragment, AllData C .fragment n) ∧
    (∀ e ∈ (component C t h).options, AllData C .fragment (.element e)) ∧
    ∀ s ∈ (component C t h).scripts, IsSlice C s.content := by
  unfold component
  split
  · rename_i n i j cs h
    have hn : ∀ x ∈ (picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).filterMap
        (fun c => if c.1.label = .nt NT.Node then some (node C c.1 (child_ok h c.2.1)) else none),
        AllData C .fragment x := by
      intro x hx
      simp only [List.mem_filterMap] at hx
      obtain ⟨c, -, hx⟩ := hx
      split at hx
      · rename_i hl
        cases hx
        cases ht with
        | node _ htc => exact (good c.1 _ (htc _ c.2.1)).node (.inl hl)
      · cases hx
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact hn x (List.mem_filter.mp hx).1
    · intro e he
      simp only [List.mem_filterMap] at he
      obtain ⟨x, hx, he⟩ := he
      split at he
      · split at he
        · cases he
          exact hn _ (by simpa only [List.mem_filterMap] using hx)
        · cases he
      · cases he
    · intro s hs
      simp only [List.mem_filterMap] at hs
      obtain ⟨c, -, hs⟩ := hs
      split at hs
      · cases hs
        unfold script
        split
        · simp only
          split
          · exact jsOf_slice _ _
          · rfl
        · rfl
      · cases hs
  · simp

theorem occurs_data {c : Component} (h1 : ∀ n ∈ c.fragment, AllData C .fragment n)
    (h2 : ∀ e ∈ c.options, AllData C .fragment (.element e)) {m : Mode} {n : Node}
    (h : Occurs c m n) : AllData C m n := by
  induction h with
  | template h => exact h1 _ h
  | options h => exact h2 _ h
  | inside _ hl hn ih => cases ih with | mk _ h => exact h _ hl _ hn

/-- **Where character references are decoded** (sec-character-references), for every source text, all
    answers `X` of the external nonterminals and every table: the data of every node of the abstract
    syntax that `Build.construct` gives, at any depth, is that of `NodeData`. -/
theorem construct_good {X : Ext} {c : Component} (h : construct C X = some c) :
    (∀ m n, Occurs c m n → NodeData C m n) ∧ ∀ s ∈ c.scripts, IsSlice C s.content := by
  obtain ⟨ts, hts, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hts
  have ht := tree_full (interp_sound hI)
  unfold build at hb
  split at hb
  · rename_i t
    split at hb
    · rename_i hk
      have ht : Tree (NodeFull C.S) t := ht t (List.mem_singleton.mpr rfl)
      have hc := component_ok (h := hk) ht
      rw [Option.some.inj hb] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      exact ⟨fun m n ho => by cases occurs_data h1 h2 ho with | mk h _ => exact h, h3⟩
    · cases hb
  · cases hb

/-! ## The requirements -/

/-- **The value of a text node** (sec-text-syntax, text.charref.named to text.charref.windows-1252):
    every text node of a fragment is a run of text of the source, as long as possible (`TextPlace`),
    and has the value DecodeCharacterReferences(raw, false) of it. The theorems of `Pkg02Markup02.lean`
    with `inAttribute` false give that value. (The content of a `textarea` is not in the mode
    `fragment`, see `textarea_decoded`.) -/
theorem text_decoded {X : Ext} {c : Component} (h : construct C X = some c) {t : Text}
    (ho : Occurs c .fragment (.text t)) :
    TextPlace C.S t.span.start t.span.stop ∧
      t.data = cpsToString (decodeCharRefs C.refs false (C.cps t.span.start t.span.stop)) :=
  have h := ((construct_good h).1 _ _ ho).1 t rfl
  ⟨h.2.2 rfl, h.2.1⟩

/-- **text.charref.no-other-decoding**: the JavaScript of a component, in expression tags, attribute
    values, directives, blocks, tags and scripts, the data of its comments and the texts of its nested
    `script` and `style` elements are the source text, whatever references it contains: `C.str` is the
    slice of the source text, without the table of references. -/
theorem no_other_decoding {X : Ext} {c : Component} (h : construct C X = some c) :
    (∀ m n, Occurs c m n → ∀ j ∈ jsOfNode n, j.text = C.str j.span.start j.span.stop) ∧
    (∀ s ∈ c.scripts, s.content.text = C.str s.content.span.start s.content.span.stop) ∧
    (∀ m d, Occurs c m (.comment d) → d.data = C.str (d.span.start + 4) (d.span.stop - 3)) ∧
    (∀ m e, Occurs c m (.element e) → isRawText e = true →
      ∀ t, .text t ∈ e.children → t.data = C.str t.span.start t.span.stop) := by
  obtain ⟨h1, h2⟩ := construct_good h
  refine ⟨fun m n ho => (h1 m n ho).2.2.2, h2, fun m d ho => (h1 m _ ho).2.1 d rfl, ?_⟩
  intro m e ho hr t ht
  have := Occurs.inside ho (List.mem_singleton.mpr rfl) ht
  have hm : modeIn (.element e) = .raw := by simp [modeIn, hr]
  rw [hm] at this
  exact ((h1 _ _ this).1 t rfl).2.1

/-- **markup.textarea.decoding**: when the content of a `textarea` element, anywhere in a component,
    contains an expression tag, the content is the source text `S[a, b)` from the `>` of the start tag
    to the end tag (`AreaPlace`) divided at its expression tags (`Runs`), and each text between them has the value
    DecodeCharacterReferences(raw, true) of its source text. -/
theorem textarea_decoded {X : Ext} {c : Component} (h : construct C X = some c) {m : Mode} {e : Element}
    (ho : Occurs c m (.element e)) (ht : isTextarea e = true)
    (hx : ∃ t, .expressionTag t ∈ e.children) :
    (∃ a b cs, AreaPlace C.S a b e.span.stop ∧ Runs C .attribute a b cs ∧
      e.children = cs.map chunkNode) ∧
    ∀ t, .text t ∈ e.children → t.raw = C.str t.span.start t.span.stop ∧
      t.data = cpsToString (decodeCharRefs C.refs true (C.cps t.span.start t.span.stop)) := by
  obtain ⟨h1, -⟩ := construct_good h
  obtain ⟨x, hx⟩ := hx
  have hr : isRawText e = false := by
    simp only [isTextarea, Bool.and_eq_true, beq_iff_eq] at ht
    simp [isRawText, ht.2]
  have hm : modeIn (.element e) = .attribute := by
    have : e.children.any isExprTag = true := List.any_eq_true.mpr ⟨_, hx, rfl⟩
    simp [modeIn, hr, ht, this]
  constructor
  · rcases ((h1 _ _ ho).2.2.1 e rfl).2 ht with h' | h'
    · rw [h'] at hx; cases hx
    · rw [hm] at h'; exact h'
  · intro t htc
    have := Occurs.inside ho (List.mem_singleton.mpr rfl) htc
    rw [hm] at this
    have := (h1 _ _ this).1 t rfl
    exact ⟨this.1, this.2.1⟩

/-- **The text parts of attribute values** (sec-attribute-values, text.charref.attribute-without-semicolon,
    text.charref.attribute-line-feed): in every attribute and directive value of a component, each text
    chunk has the value DecodeCharacterReferences(raw, true) of its source text. -/
theorem attribute_decoded {X : Ext} {c : Component} (h : construct C X = some c) {m : Mode} {e : Element}
    (ho : Occurs c m (.element e)) {it : AttrItem} (hi : it ∈ e.attributes) {q : Quote}
    {cs : List Chunk} (hv : itemValue it = some (.chunks q cs)) :
    (∃ a b, Runs C .attribute a b cs) ∧ ∀ raw data sp, .text raw data sp ∈ cs →
      raw = C.str sp.start sp.stop ∧
      data = cpsToString (decodeCharRefs C.refs true (C.cps sp.start sp.stop)) := by
  have hr := ((((construct_good h).1 _ _ ho).2.2.1 e rfl).1 it hi).1 _ hv |>.1 q cs rfl
  refine ⟨hr, ?_⟩
  obtain ⟨a, b, hr⟩ := hr
  exact fun raw data sp ht => runs_text hr ht

/-- **Where the texts of an attribute value are** (sec-attribute-values, attr.eval.text): the text
    divided into the chunks of the value of an attribute is the one that is written after the name and
    `=` of the attribute, up to its end, without the quotes (`AttrPlace`). -/
theorem attribute_place_ok {X : Ext} {c : Component} (h : construct C X = some c) {m : Mode} {e : Element}
    (ho : Occurs c m (.element e)) {at' : Attribute} (hi : .attribute at' ∈ e.attributes) :
    AttrPlace C at' :=
  ((((construct_good h).1 _ _ ho).2.2.1 e rfl).1 _ hi).2 _ rfl

/-- A text-only value (attr.eval.text): it has no expression chunk; it is then one text, or empty. -/
theorem textOnly_value {m : Mode} {a b : Nat} {cs : List Chunk} (h : Runs C m a b cs)
    (ht : ∀ e sp, .expression e sp ∉ cs) :
    (cs = [] ∧ b ≤ a) ∨ cs = [.text (C.str a b) (m.value C a b) ⟨a, b⟩] := by
  cases h with
  | text => exact .inr rfl
  | nil h => exact .inl ⟨rfl, h⟩
  | expression => exact absurd (List.mem_cons_self ..) (ht _ _)
  | textExpression => exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (ht _ _)

end SvelteSyntax.Pkg02Markup02
