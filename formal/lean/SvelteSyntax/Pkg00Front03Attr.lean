/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the attributes and directives of two source
  texts with the same skeleton are the same up to positions (notation.ws.in-tags: "between the
  name, attributes, `=` and value of a start tag", notation.ws.optional).
-/
import SvelteSyntax.Pkg00Front03Rel

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

/-- The inputs of two constructions that the theorems compare (sec-grammar-notation-abstract-syntax):
    the same parse parameter and character reference table; external nonterminals that respect
    sec-external-nonterminals-conventions; the top-level statements of a program that depend on
    the program, and on its position only through their own positions (sec-script-content); and type
    parameters that are closed inside the match of `@SnippetParameters`, which
    sec-externalsnippetparameters step 2 requires. -/
structure Inputs (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) : Prop where
  ts : C₁.ts = C₂.ts
  refs : C₁.refs = C₂.refs
  ext₁ : ExtSound External.mayBeEmpty C₁.S X₁
  ext₂ : ExtSound External.mayBeEmpty C₂.S X₂
  topLevel : ∀ a b, eJs a = eJs b →
    (C₁.topLevel a).map eTopLevel = (C₂.topLevel b).map eTopLevel
  snippet₁ : ∀ a b, X₁ .snippetParameters a = some b → C₁.S[a]? = some 60 → angleClose C₁.S a < b
  snippet₂ : ∀ a b, X₂ .snippetParameters a = some b → C₂.S[a]? = some 60 → angleClose C₂.S a < b

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- Two trees with the same text (sec-grammar-notation-semantics). -/
structure T (S₁ S₂ : Array Nat) (t₁ t₂ : PNode) : Prop where
  text : slice S₁ t₁.start t₁.stop = slice S₂ t₂.start t₂.stop
  le₁ : t₁.start ≤ t₁.stop
  le₂ : t₂.start ≤ t₂.stop
  in₁ : t₁.stop ≤ S₁.size
  in₂ : t₂.stop ≤ S₂.size

/-- **Corresponding matches of a nonterminal that uses neither `_` nor `__`, and of an external
    nonterminal, have the same text** (sec-white-space-syntax). -/
theorem H.text (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hs : ∀ n, t₁.label = .nt n → solidNts.contains n = true) : T C₁.S C₂.S t₁ t₂ := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -, -, hN, h1, h2, h3, h4, -⟩
  · obtain ⟨⟨⟨l1, s1, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨l2, s2, b', Γ', Δ', hb', m2⟩, -⟩, hi⟩ := hN
    rw [hb] at hb'; cases hb'
    have hs := solid_rule (n := n) hb (hs n rfl)
    refine ⟨?_, l1, l2, s1, s2⟩
    have := congrArg textL hi
    rwa [solid_text E.ext₁ m1 rfl hs, solid_text E.ext₂ m2 rfl hs] at this
  · exact ⟨hN, h1, h3, h2, h4⟩

/-- Whether the text of a tree with this label is in the skeleton (sec-white-space-syntax). -/
def solidLabel : Label → Bool
  | .nt n => solidNts.contains n
  | .ext _ => true

/-- `H.text` from the label that the construction asks for (sec-grammar-notation-abstract-syntax). -/
theorem H.text_of (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    {ls : List Label} (hl : ls.contains t₁.label = true)
    (hs : ls.all solidLabel = true := by decide) : T C₁.S C₂.S t₁ t₂ :=
  h.text E fun n hn => by
    have := List.all_eq_true.mp hs t₁.label (List.contains_iff_mem.mp hl)
    rwa [hn] at this

/-- Trees with the same text give the same string (sec-grammar-notation-semantics). -/
theorem T.textOf {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) : C₁.textOf t₁ = C₂.textOf t₂ :=
  congrArg cpsToString h.text

/-- Trees with the same text give the same fragment up to its position
    (sec-grammar-notation-abstract-syntax). -/
theorem T.js {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) (k : JsKind) :
    eJs (C₁.jsOf k t₁) = eJs (C₂.jsOf k t₂) := by
  have h1 := jsOf_text C₁ k t₁ h.le₁ h.in₁
  have h2 := jsOf_text C₂ k t₂ h.le₂ h.in₂
  rw [h.text, ← h2] at h1
  have kind : ∀ (C : Ctx) t, (C.jsOf k t).kind = k := by intro C t; cases k <;> rfl
  simp only [eJs, h1, kind]

/-- Trees with the same text give the same identifier up to its position (sec-identifier-syntax). -/
theorem T.ident {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) :
    eIdent (C₁.identOf t₁) = eIdent (C₂.identOf t₂) := by
  simp only [eIdent, Ctx.identOf, h.textOf]

/-- Corresponding nodes of one nonterminal and their children (sec-grammar-notation-goal). -/
theorem H.node (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    {ls : List Label} (hl : ls.contains t₁.label = true)
    (hs : ∀ l ∈ ls, ∃ n, l = .nt n) :
    ∃ n i₁ j₁ c₁ i₂ j₂ c₂, t₁ = .node n i₁ j₁ (hideL c₁) ∧ t₂ = .node n i₂ j₂ (hideL c₂) ∧
      N C₁.S X₁ C₂.S X₂ n i₁ j₁ c₁ i₂ j₂ c₂ ∧ .nt n ∈ ls ∧
      All₂ (H C₁.S X₁ C₂.S X₂) (hideL c₁) (hideL c₂) := by
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ |
    ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · exact ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, List.contains_iff_mem.mp hl,
      kids_rel hN.d₁.2 hN.d₂.2 hN.its⟩
  · obtain ⟨n, hn⟩ := hs _ (List.contains_iff_mem.mp hl)
    cases hn

/-! ## Attribute values -/

/-- Two sequences of code points and trees agree part by part (sec-grammar-notation-goal). -/
theorem split_tree {a b : List Nat} {x y : Item} {r s : List Item} (hx : ∀ c, x ≠ .char c)
    (hy : ∀ c, y ≠ .char c) (h : a.map Item.char ++ x :: r = b.map Item.char ++ y :: s) :
    a = b ∧ x = y ∧ r = s := by
  induction a generalizing b with
  | nil => cases b with
    | nil => cases h; exact ⟨rfl, rfl, rfl⟩
    | cons c b => exact absurd (List.cons.inj h).1 (hx c)
  | cons c a ih => cases b with
    | nil => exact absurd (List.cons.inj h).1.symm (hy c)
    | cons d b =>
      rw [List.map_cons, List.map_cons, List.cons_append, List.cons_append, List.cons.injEq,
        Item.char.injEq] at h
      obtain ⟨h1, h2, h3⟩ := ih h.2
      exact ⟨by rw [h.1, h1], h2, h3⟩

/-- The first tree of two sequences of items (sec-grammar-notation-goal). -/
theorem items_cons_inj {S₁ S₂ : Array Nat} {i₁ j₁ i₂ j₂ : Nat} {t₁ t₂ : PNode} {c₁ c₂ : Forest}
    (h : items S₁ i₁ j₁ (t₁ :: c₁) = items S₂ i₂ j₂ (t₂ :: c₂)) :
    slice S₁ i₁ t₁.start = slice S₂ i₂ t₂.start ∧ itemT S₁ t₁ = itemT S₂ t₂ ∧
      items S₁ t₁.stop j₁ c₁ = items S₂ t₂.stop j₂ c₂ :=
  split_tree (itemT_ne_char S₁ t₁) (itemT_ne_char S₂ t₂) h

/-- A sequence with a tree is not a text (sec-grammar-notation-goal). -/
theorem items_nil_cons {S₁ S₂ : Array Nat} {i₁ j₁ i₂ j₂ : Nat} {t₂ : PNode} {c₂ : Forest} :
    items S₁ i₁ j₁ [] ≠ items S₂ i₂ j₂ (t₂ :: c₂) := by
  intro h
  exact absurd (items_chars (l := slice S₁ i₁ j₁) h.symm).1 (by simp)

/-- A chunk of text (sec-attribute-values) of two equal ranges. -/
theorem text_rel (E : Inputs C₁ X₁ C₂ X₂) (q : Bool) {a₁ b₁ a₂ b₂ : Nat}
    (h : slice C₁.S a₁ b₁ = slice C₂.S a₂ b₂) (h1 : b₁ ≤ C₁.S.size) (h2 : b₂ ≤ C₂.S.size) :
    (if a₁ < b₁ then [Chunk.text (C₁.str a₁ b₁) (C₁.decoded q a₁ b₁) ⟨a₁, b₁⟩] else []).map eChunk =
      (if a₂ < b₂ then [Chunk.text (C₂.str a₂ b₂) (C₂.decoded q a₂ b₂) ⟨a₂, b₂⟩] else []).map
        eChunk := by
  have hl := len_eq h h1 h2
  have e1 : C₁.str a₁ b₁ = C₂.str a₂ b₂ := congrArg cpsToString h
  have e2 : C₁.decoded q a₁ b₁ = C₂.decoded q a₂ b₂ := by
    show cpsToString (decodeCharRefs C₁.refs q (slice C₁.S a₁ b₁)) =
      cpsToString (decodeCharRefs C₂.refs q (slice C₂.S a₂ b₂))
    rw [E.refs, h]
  by_cases h3 : a₁ < b₁
  · rw [ite_eq_left h3, ite_eq_left (by omega)]; simp only [List.map, eChunk, e1, e2]
  · rw [ite_eq_right h3, ite_eq_right (by omega)]

/-- **The chunks of an attribute value** (sec-attribute-values) are the same up to positions when
    the items between the same positions are. -/
theorem chunks_rel (E : Inputs C₁ X₁ C₂ X₂) (q : Bool) : ∀ {c₁ c₂ : Forest} {i₁ j₁ i₂ j₂ : Nat}
    {e₁ e₂ : List (Js × Span)}, items C₁.S i₁ j₁ c₁ = items C₂.S i₂ j₂ c₂ → Tiled i₁ c₁ j₁ →
      Tiled i₂ c₂ j₂ → j₁ ≤ C₁.S.size → j₂ ≤ C₂.S.size → e₁.map (·.2) = c₁.map spanOf →
      e₂.map (·.2) = c₂.map spanOf → e₁.map (eJs ·.1) = e₂.map (eJs ·.1) →
      (chunksIn C₁ q i₁ j₁ e₁).map eChunk = (chunksIn C₂ q i₂ j₂ e₂).map eChunk := by
  intro c₁
  induction c₁ with
  | nil =>
    intro c₂ i₁ j₁ i₂ j₂ e₁ e₂ h t₁ t₂ h₁ h₂ s₁ s₂ he
    cases c₂ with
    | cons => exact absurd h items_nil_cons
    | nil =>
      have e1 : e₁ = [] := by simpa using s₁
      have e2 : e₂ = [] := by simpa using s₂
      subst e1 e2
      have hs := (items_chars (l := slice C₂.S i₂ j₂) h).2
      simpa only [chunksIn, chunksIn.go] using text_rel E q hs h₁ h₂
  | cons a c₁ ih =>
    intro c₂ i₁ j₁ i₂ j₂ e₁ e₂ h t₁ t₂ h₁ h₂ s₁ s₂ he
    cases c₂ with
    | nil => exact absurd h.symm items_nil_cons
    | cons b c₂ =>
      cases e₁ with
      | nil => cases s₁
      | cons x e₁ => cases e₂ with
        | nil => cases s₂
        | cons y e₂ =>
          obtain ⟨x, sx⟩ := x
          obtain ⟨y, sy⟩ := y
          simp only [List.map_cons, List.cons.injEq] at s₁ s₂ he
          obtain ⟨h1, h2, h3⟩ := items_cons_inj h
          have l1 := t₁.2.2.le
          have l2 := t₂.2.2.le
          have l3 := t₁.2.1
          have l4 := t₂.2.1
          have ih := ih h3 t₁.2.2 t₂.2.2 h₁ h₂ s₁.2 s₂.2 he.2
          simp only [chunksIn] at ih
          obtain ⟨rfl, s₁⟩ := s₁
          obtain ⟨rfl, s₂⟩ := s₂
          simp only [chunksIn, chunksIn.go, List.map_append]
          rw [show (spanOf a).stop = a.stop from rfl, show (spanOf b).stop = b.stop from rfl, ih]
          have := text_rel E q h1 (by omega : a.start ≤ _) (by omega : b.start ≤ _)
          rw [show (spanOf a).start = a.start from rfl, show (spanOf b).start = b.start from rfl,
            this]
          simp only [List.map_cons, List.map_nil, eChunk, he.1]

/-- The first children with a label, without the proofs (sec-grammar-notation-abstract-syntax). -/
theorem picks_val (ls : List Label) : ∀ cs : Forest,
    (picks ls cs).map (·.1) = cs.filter (ls.contains ·.label)
  | [] => rfl
  | c :: cs => by
    have ih := picks_val ls cs
    unfold picks
    by_cases hc : ls.contains c.label = true
    · rw [dite_eq_left hc, List.filter_cons, ite_eq_left hc, ← ih]
      simp only [List.map_cons, List.map_map]; rfl
    · rw [dite_eq_right hc, List.filter_cons, ite_eq_right hc, ← ih]
      simp only [List.map_map]; rfl

/-- The expressions of an attribute value or of the content of a `textarea` element
    (sec-attribute-values, sec-raw-text-elements), as the construction takes them. -/
def exprsOf (C : Ctx) (cs : Forest) (h : ∀ c ∈ cs, Ok c) : List (Js × Span) :=
  (picks [.nt NT.AttributeValueExpression] cs).map fun c => aveExpr C c.1 (h c.1 c.2.1)

/-- The value of an `AttributeValue` on `[i, j)` from its expressions (sec-attribute-values): the
    definition of `attrValue`. -/
def valueOf (C : Ctx) (i j : Nat) (exprs : List (Js × Span)) : AttrValue :=
  match C.at? i with
  | some 34 | some 39 =>
    let q : Quote := if C.at? i == some 34 then .double else .single
    if i + 1 + 1 ≥ j + 1 && exprs.isEmpty then .chunks q [.text "" "" ⟨i + 1, i + 1⟩]
    else
      let cs' := chunksIn C true (i + 1) (j - 1) exprs
      .chunks q (if cs'.isEmpty then [.text "" "" ⟨i + 1, i + 1⟩] else cs')
  | _ =>
    match exprs with
    | [(e, sp)] => if sp.start == i && sp.stop == j then .expression e false sp
                   else .chunks .unquoted (chunksIn C true i j exprs)
    | _ => .chunks .unquoted (chunksIn C true i j exprs)

/-- `attrValue` is `valueOf` (sec-attribute-values). -/
theorem attrValue_eq (C : Ctx) {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) :
    attrValue C (.node n i j cs) h = valueOf C i j (exprsOf C cs fun _ hc => child_ok h hc) := rfl

/-- The expressions correspond, and their spans are those of the trees (sec-attribute-values). -/
theorem exprs_rel (E : Inputs C₁ X₁ C₂ X₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : N C₁.S X₁ C₂.S X₂ n i₁ j₁ c₁ i₂ j₂ c₂)
    (hn : n = NT.AttributeValue ∨ n = NT.RegularElementTextareaContent)
    (h₁ : ∀ c ∈ hideL c₁, Ok c) (h₂ : ∀ c ∈ hideL c₂, Ok c) :
    (exprsOf C₁ (hideL c₁) h₁).map (·.2) = c₁.map spanOf ∧
      (exprsOf C₂ (hideL c₂) h₂).map (·.2) = c₂.map spanOf ∧
      (exprsOf C₁ (hideL c₁) h₁).map (eJs ·.1) = (exprsOf C₂ (hideL c₂) h₂).map (eJs ·.1) := by
  have spans : ∀ {C : Ctx} {X : Ext} {i j : Nat} {c : Forest}, DerT C.S X (.node n i j c) →
      (h : ∀ x ∈ hideL c, Ok x) → (exprsOf C (hideL c) h).map (·.2) = c.map spanOf := by
    intro C X i j c d h
    have hl : ∀ t ∈ c, t.label = .nt NT.AttributeValueExpression := by
      obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, -⟩ := d
      have h1 := List.all_eq_true.mp value_table n (by rcases hn with rfl | rfl <;> decide)
      rw [hb] at h1
      intro t ht
      simpa using trees_all hm rfl h1 t ht
    have hf : hideL c = c.map hid := by
      rw [hideL_filter d.2, List.filter_eq_self.mpr]
      intro t ht
      have := hl t ht
      cases t with
      | node m a b cs =>
        have : m = NT.AttributeValueExpression := by simpa [PNode.label] using this
        subst this; rfl
      | ext => cases this
    have h2 : (exprsOf C (hideL c) h).map (·.2) =
        ((picks [.nt NT.AttributeValueExpression] (hideL c)).map (·.1)).map spanOf := by
      simp only [exprsOf, List.map_map]
      apply List.map_congr_left
      intro a _
      obtain ⟨a, ha, hl⟩ := a
      cases a with
      | node m a b cs =>
        simp only [Function.comp, aveExpr]
        split <;> rfl
      | ext => rfl
    rw [h2, picks_val, hf, List.filter_eq_self.mpr, List.map_map]
    · apply List.map_congr_left
      intro a _
      cases a <;> rfl
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have : (hid u).label = u.label := by cases u <;> rfl
      rw [this, hl u hu]; decide
  refine ⟨spans h.d₁ h₁, spans h.d₂ h₂, ?_⟩
  simp only [exprsOf, List.map_map]
  refine (picks_rel _ (kids_rel h.d₁.2 h.d₂.2 h.its)).map_eq ?_
  rintro ⟨a, ha, hl⟩ ⟨b, hb, hl'⟩ hab
  dsimp only at hab
  obtain ⟨m, a₁, b₁, x₁, a₂, b₂, x₂, rfl, rfl, hN, hm, hk⟩ := hab.node E hl (by simp)
  have hm : m = NT.AttributeValueExpression := by simpa using hm
  subst hm
  simp only [Function.comp, aveExpr, dite_true]
  exact ((need_rel _ _ _ _ hk).text_of E (need _ _ _).2.2).js _

/-- **Attribute values are the same up to positions** (sec-attributes-syntax,
    sec-attribute-values). -/
theorem attrValue_rel (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : [Label.nt NT.AttributeValue].contains t₁.label = true) (h₁ : Ok t₁) (h₂ : Ok t₂) :
    eValue (attrValue C₁ t₁ h₁) = eValue (attrValue C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp)
  have hn : n = NT.AttributeValue := by simpa using hn
  subst hn
  obtain ⟨s₁, s₂, he⟩ := exprs_rel E hN (.inl rfl) (fun c hc => child_ok h₁ hc)
    (fun c hc => child_ok h₂ hc)
  obtain ⟨⟨⟨l1, z1, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨l2, z2, b', Γ', Δ', hb', m2⟩, -⟩, hi⟩ := hN
  rw [hb] at hb'; cases hb'
  have v1 := value_shape E.ext₁ hb m1
  have v2 := value_shape E.ext₂ hb m2
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  have hq : ∀ q, q = 34 ∨ q = 39 → (C₁.S[i₁]? = some q ↔ C₂.S[i₂]? = some q) := by
    intro q hq
    constructor
    · intro h
      obtain ⟨-, -, h4⟩ := v1 q hq h
      exact (items_uncons (hi ▸ h4) t2).1
    · intro h
      obtain ⟨-, -, h4⟩ := v2 q hq h
      exact (items_uncons (hi.symm ▸ h4) t1).1
  rw [attrValue_eq, attrValue_eq]
  generalize exprsOf C₁ (hideL c₁) _ = e₁ at s₁ he ⊢
  generalize exprsOf C₂ (hideL c₂) _ = e₂ at s₂ he ⊢
  have quot : ∀ (q : Nat) (Q : Quote), q = 34 ∨ q = 39 → C₁.S[i₁]? = some q →
      eValue (.chunks Q (if (chunksIn C₁ true (i₁ + 1) (j₁ - 1) e₁).isEmpty then
          [.text "" "" ⟨i₁ + 1, i₁ + 1⟩] else chunksIn C₁ true (i₁ + 1) (j₁ - 1) e₁)) =
      eValue (.chunks Q (if (chunksIn C₂ true (i₂ + 1) (j₂ - 1) e₂).isEmpty then
          [.text "" "" ⟨i₂ + 1, i₂ + 1⟩] else chunksIn C₂ true (i₂ + 1) (j₂ - 1) e₂)) ∧
      ¬ (i₁ + 1 + 1 ≥ j₁ + 1) ∧ ¬ (i₂ + 1 + 1 ≥ j₂ + 1) := by
    intro q Q hq' h
    obtain ⟨k1, k2, k3⟩ := v1 q hq' h
    obtain ⟨k4, k5, k6⟩ := v2 q hq' ((hq q hq').mp h)
    refine ⟨?_, by omega, by omega⟩
    rw [k3, k6] at hi
    have hi := List.append_cancel_right (List.cons.inj hi).2
    have := chunks_rel E true hi k2 k5 (by omega) (by omega) s₁ s₂ he
    have hem : (chunksIn C₁ true (i₁ + 1) (j₁ - 1) e₁).isEmpty =
        (chunksIn C₂ true (i₂ + 1) (j₂ - 1) e₂).isEmpty := by
      rw [← List.isEmpty_map (f := eChunk), this, List.isEmpty_map]
    simp only [eValue, hem]
    split
    · rfl
    · rw [this]
  by_cases h34 : C₁.S[i₁]? = some 34
  · obtain ⟨g, n1, n2⟩ := quot 34 .double (.inl rfl) h34
    have h34' := (hq 34 (.inl rfl)).mp h34
    simpa only [valueOf, Ctx.at?, h34, h34', n1, n2, decide_false, Bool.false_and,
      Bool.false_eq_true, ite_false, BEq.rfl, ite_true] using g
  by_cases h39 : C₁.S[i₁]? = some 39
  · obtain ⟨g, n1, n2⟩ := quot 39 .single (.inr rfl) h39
    have h39' := (hq 39 (.inr rfl)).mp h39
    have hne : ((some 39 : Option Nat) == some 34) = false := rfl
    simpa only [valueOf, Ctx.at?, h39, h39', n1, n2, decide_false, Bool.false_and,
      Bool.false_eq_true, ite_false, hne] using g
  have h34' : C₂.S[i₂]? ≠ some 34 := fun h => h34 ((hq 34 (.inl rfl)).mpr h)
  have h39' : C₂.S[i₂]? ≠ some 39 := fun h => h39 ((hq 39 (.inr rfl)).mpr h)
  have all := chunks_rel E true hi t1 t2 z1 z2 s₁ s₂ he
  have norm : ∀ (C : Ctx) (i j : Nat) (e : List (Js × Span)), C.S[i]? ≠ some 34 →
      C.S[i]? ≠ some 39 → valueOf C i j e = match e with
        | [(e', sp)] => if sp.start == i && sp.stop == j then .expression e' false sp
                       else .chunks .unquoted (chunksIn C true i j e)
        | _ => .chunks .unquoted (chunksIn C true i j e) := by
    intro C i j e h1 h2
    unfold valueOf
    split
    · rename_i h; exact absurd h h1
    · rename_i h; exact absurd h h2
    · rfl
  rw [norm C₁ _ _ _ h34 h39, norm C₂ _ _ _ h34' h39']
  have he' := congrArg List.length he
  rw [List.length_map, List.length_map] at he'
  rcases e₁ with _ | ⟨⟨x, sx⟩, _ | ⟨x', e₁⟩⟩
  · rcases e₂ with _ | ⟨y, e₂⟩
    · simp only [eValue, all]
    · cases he'
  · rcases e₂ with _ | ⟨⟨y, sy⟩, _ | ⟨y', e₂⟩⟩
    · cases he'
    rotate_left
    · cases he'
    have s₁' := congrArg List.length s₁
    have s₂' := congrArg List.length s₂
    rw [List.length_map, List.length_map] at s₁' s₂'
    rcases c₁ with _ | ⟨a, _ | ⟨a', c₁⟩⟩
    · cases s₁'
    rotate_left
    · cases s₁'
    rcases c₂ with _ | ⟨b, _ | ⟨b', c₂⟩⟩
    · cases s₂'
    rotate_left
    · cases s₂'
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at s₁ s₂ he
    subst s₁ s₂
    obtain ⟨h1, -, h3⟩ := items_cons_inj hi
    have h3 := (items_chars (l := slice C₂.S b.stop j₂) h3).2
    have la := t1.1
    have lb := t2.1
    have la' : a.stop ≤ j₁ := t1.2.2
    have lb' : b.stop ≤ j₂ := t2.2.2
    have l1' := t1.2.1
    have l2' := t2.2.1
    have r1 := len_eq h1 (by omega) (by omega)
    have r2 := len_eq h3 z1 z2
    have e1 : ((spanOf a).start == i₁ && (spanOf a).stop == j₁) =
        ((spanOf b).start == i₂ && (spanOf b).stop == j₂) := by
      rw [Bool.eq_iff_iff]
      simp only [spanOf, Bool.and_eq_true, beq_iff_eq]
      omega
    simp only [e1]
    split
    · simp only [eValue, he]
    · simp only [eValue, all]
  · rcases e₂ with _ | ⟨y, _ | ⟨y', e₂⟩⟩
    · cases he'
    · cases he'
    · simp only [eValue, all]

end

end SvelteSyntax.Pkg00Front03
