/-
  Annex D.3 (SvelteStatic), package 01-source-text-09: the `<svelte:options>` elements of the source
  text (sec-svelte-options-syntax, sec-component-structure).

  The theorems about options.element.placement and options.element.content are on the abstract
  syntax: `Component.options` has the elements at the top level, the template has the others, and
  the content is the list `Element.children`. For the abstract syntax that `SvelteSyntax.Build`
  constructs from a match of the grammar, `options_at_top` and `options_nested` say that this split is
  that of the source text, and `options_content` says when the content is empty: a white space text or
  a comment between the tags is content (`Pkg16SpecialElements01.text_is_node`,
  `Pkg16SpecialElements01.comment_is_node`).
-/
import SvelteStatic.Pkg16SpecialElements01Build

namespace SvelteStatic.Pkg01SourceText09

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteStatic.Pkg16SpecialElements01

/-! ## The top level -/

/-- The nodes of the root fragment of the source text: the `Node` matches of `Component` in source
    order, with the `<svelte:options>` elements (sec-component-syntax). -/
def rootNodes (C : Build.Ctx) : (t : PNode) → Ok t → List Node
  | .node _ _ _ cs, h =>
    (picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs).filterMap fun c =>
      if c.1.label = .nt NT.Node then some (node C c.1 (child_ok h c.2.1)) else none
  | .ext _ _ _, _ => []

/-- **options.element.placement, "at the top level of the component"**: an element is in
    `Component.options` exactly when it is a `<svelte:options>` element among the nodes of the root
    fragment, and the root fragment of the template has the other nodes. -/
theorem options_at_top (C : Build.Ctx) (t : PNode) (h : Ok t) :
    (∀ e, e ∈ (component C t h).options ↔ .element e ∈ rootNodes C t h ∧ e.form = .options) ∧
    ∀ n, n ∈ (component C t h).fragment ↔ n ∈ rootNodes C t h ∧
      ∀ e, n = .element e → e.form ≠ .options := by
  cases t with
  | ext a b d => rw [component]; simp [rootNodes]
  | node n i j cs =>
    rw [component]
    unfold rootNodes
    constructor
    · intro e
      dsimp only
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨nd, hn, he⟩
        split at he
        · split at he
          · rename_i hf; cases he; exact ⟨hn, (form_beq _ _).mp hf⟩
          · cases he
        · cases he
      · rintro ⟨hn, hf⟩
        exact ⟨_, hn, by simp [(form_beq _ _).mpr hf]⟩
    · intro nd
      rw [List.mem_filter]
      refine and_congr_right fun _ => ?_
      cases nd with
      | element e =>
        simp only [isOptions, Bool.not_eq_true', Node.element.injEq, forall_eq']
        rw [← Bool.not_eq_true, form_beq]
      | _ => simp [isOptions]

/-- **options.element.placement, "not at the top level"**: a `<svelte:options>` element of the
    template is at a position below a node of the root fragment (inside an element of any form or a
    block, `Pkg16SpecialElements01.nested_inside`). -/
theorem options_nested (C : Build.Ctx) (t : PNode) (h : Ok t) {p : List Nat} {e : Element}
    (hp : ElemAt (component C t h).fragment p e) (hf : e.form = .options) : 1 < p.length := by
  cases hp with
  | here hi =>
    exact absurd hf (((options_at_top C t h).2 _).mp (List.mem_of_getElem? hi) |>.2 e rfl)
  | nested _ _ _ => simp

/-- `options_nested` for the abstract syntax of a whole source text (`Build.construct`,
    sec-grammar-notation-goal). -/
theorem options_nested_source {C : Build.Ctx} {X : Ext} {c : Component}
    (hc : construct C X = some c) {p : List Nat} {e : Element} (hp : ElemAt c.fragment p e)
    (hf : e.form = .options) : 1 < p.length := by
  unfold construct at hc
  obtain ⟨ts, _, hb⟩ := Option.bind_eq_some_iff.mp hc
  unfold build at hb
  split at hb
  · split at hb
    · rename_i h; cases hb; exact options_nested C _ h hp hf
    · cases hb
  · cases hb

/-! ## The content -/

variable {S : Array Nat} {X : Ext}

theorem not_inv {e : Expr} {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {ts : Forest}
    (h : MatchT grammar S X (.not e) i Γ (some (j, Γ', ts))) : j = i ∧ ts = [] ∧ Γ' = Γ := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | @not _ _ _ r' _ =>
    cases r' with
    | none =>
      have hr : some (j, Γ', ts) = some (i, Γ, []) := hr
      cases hr; exact ⟨rfl, rfl, rfl⟩
    | some p => simp at hr

/-- The definition of `SvelteOptionsElement` (sec-svelte-options-syntax). -/
theorem options_rule : grammar.rules[NT.SvelteOptionsElement]? = some
    (.seq (.lit (stringToCps "<svelte:options") false) (.seq (.not (.ref NT.ComponentTagNameChar))
      (.seq (.ref NT.StartTag) (.choice (.lit (stringToCps "/>") false)
        (.seq (.lit (stringToCps ">") false) (.seq (.ref NT.Fragment)
          (.seq (.lit (stringToCps "</svelte:options") false)
            (.seq (.ref 0) (.lit (stringToCps ">") false))))))))) := by
  decide +kernel

/-- What the content `ns` of a `<svelte:options>` element written from `i` to `j` is in the source text
    (options.element.content): after `<svelte:options` and the start tag, which ends at `a`, either
    `/>`, and there is no content; or `>`, the `Fragment` from `a + 1` to `b` and the end tag, which
    begins at `b`, and the content is empty exactly when the end tag comes immediately after the
    `>`. -/
def OptionsContent (S : Array Nat) (X : Ext) (i : Nat) (Γ : SvelteSyntax.Env) (j : Nat)
    (ns : List Node) : Prop :=
  ∃ a Γ₁, litAt S false (stringToCps "<svelte:options") i = true ∧
    Match grammar S X (.ref NT.StartTag) (i + (stringToCps "<svelte:options").length) Γ
      (some (a, Γ₁)) ∧
    ((litAt S false (stringToCps "/>") a = true ∧ j = a + 2 ∧ ns = []) ∨
      ∃ b Γ₂, litAt S false (stringToCps ">") a = true ∧
        Match grammar S X (.ref NT.Fragment) (a + 1) Γ₁ (some (b, Γ₂)) ∧
        litAt S false (stringToCps "</svelte:options") b = true ∧ (ns = [] ↔ b = a + 1))

/-- **options.element.content on the source text**, "any node, including white space text and
    comments. `<svelte:options></svelte:options>` is permitted": for every source text and every match
    of `SvelteOptionsElement` in it, the content of the element that the construction gives is
    empty exactly when the element is written with `/>` or its end tag comes immediately after its
    start tag. -/
theorem options_content (C : Build.Ctx) (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} {t : PNode} (h : Ok t)
    (hm : MatchT grammar C.S X (.ref NT.SvelteOptionsElement) i Γ (some (j, Γ', [t]))) :
    (element C t h).form = .options ∧ OptionsContent C.S X i Γ j (element C t h).children := by
  obtain ⟨cs, Γ₀, ht, m0⟩ := ref_inv hm options_rule (by decide +kernel)
  obtain ⟨a0, Γ1, ts1, ts2, h1, m1, rfl⟩ := seq_inv m0
  obtain ⟨hlt, rfl, rfl, rfl⟩ := lit_inv h1
  obtain ⟨s, Γ2, ts3, ts4, h2, m2, rfl⟩ := seq_inv m1
  obtain ⟨rfl, rfl, rfl⟩ := not_inv h2
  obtain ⟨a, Γ3, ts5, ts6, h3, m3, rfl⟩ := seq_inv m2
  obtain ⟨scs, rfl⟩ := MatchT.ref_forest h3 (by decide +kernel) rfl
  cases ht
  rw [element]
  simp only [dite_true]
  refine ⟨trivial, a, Γ3, hlt, h3.toMatch, ?_⟩
  rw [content]
  cases m3 with
  | choiceOk m4 =>
    obtain ⟨hl, rfl, rfl, -⟩ := lit_inv m4
    exact .inl ⟨hl, rfl, rfl⟩
  | choiceNext hno m4 =>
    obtain ⟨c0, Γ4, ts7, ts8, h4, m5, rfl⟩ := seq_inv m4
    obtain ⟨hgt, rfl, rfl, rfl⟩ := lit_inv h4
    obtain ⟨b, Γ5, ts9, ts10, h5, h6, rfl⟩ := seq_inv m5
    obtain ⟨fcs, Γ6, rfl, h5'⟩ := ref_inv h5
      (b := .star (.ref NT.Node)) (by decide +kernel) (by decide +kernel)
    obtain ⟨c1, Γ8, ts11, ts12, h7, h8, rfl⟩ := seq_inv h6
    obtain ⟨hend, rfl, rfl, -⟩ := lit_inv h7
    have hlen : (stringToCps ">").length = 1 := by decide
    rw [hlen] at h5 h5'
    refine .inr ⟨b, Γ5, hgt, h5.toMatch, hend, ?_⟩
    have hf : pick? contentAlts
        ([] ++ ([] ++ ([.node NT.StartTag (i + (stringToCps "<svelte:options").length) a scs] ++
          ([] ++ ([.node NT.Fragment (a + (stringToCps ">").length) b fcs] ++ ([] ++ ts12))))))
        = some ⟨.node NT.Fragment (a + (stringToCps ">").length) b fcs, by simp, rfl⟩ := rfl
    simp only [hf]
    rw [nodes_eq_nil, fragment_empty_iff hX h5']

end SvelteStatic.Pkg01SourceText09
