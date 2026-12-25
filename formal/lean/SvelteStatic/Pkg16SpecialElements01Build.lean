/-
  Annex D.3 (SvelteStatic), package 16-special-elements-01: what the content of a childless special
  element is in the source text (sec-special-elements-childless).

  `Pkg16SpecialElements01.lean` states the `no-content` requirements on the abstract syntax: the
  list `Element.children` is not empty. This file relates that list to the source text, for the
  abstract syntax that `SvelteSyntax.Build` constructs from a match of the grammar
  (sec-special-elements-syntax-grammar): it is empty exactly when the element is written with `/>`
  or when the end tag comes immediately after the `>` of the start tag
  (`special_content`), and each text, also one of white space only, and each comment of the
  content is a node of the list (`text_is_node`, `comment_is_node`). `special_form` relates the
  form of the element, which the other theorems are about, to the tag name in the source text.
-/
import SvelteStatic.FromSource
import SvelteStatic.Pkg16SpecialElements01

namespace SvelteStatic.Pkg16SpecialElements01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

/-! ## The nodes of a fragment -/

theorem picks_eq_nil {ls : List Label} : ∀ {cs : Forest},
    picks ls cs = [] ↔ ∀ c ∈ cs, ls.contains c.label = false
  | [] => by simp [picks]
  | c :: cs => by
    have ih := picks_eq_nil (ls := ls) (cs := cs)
    unfold picks
    dsimp only
    split
    · rename_i hc
      simp only [reduceCtorEq, List.mem_cons, forall_eq_or_imp, hc, Bool.true_eq_false, false_and]
    · rename_i hc
      simp only [List.map_eq_nil_iff, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨by simpa using hc, h⟩, fun h => h.2⟩

/-- The nodes of a fragment are empty exactly when no `Node` (or element with an omitted end tag)
    is matched in it (sec-fragments-syntax). -/
theorem nodes_eq_nil (C : Build.Ctx) {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) :
    nodes C (.node n i j cs) h = [] ↔
      ∀ c ∈ cs, c.label ≠ .nt NT.Node ∧ c.label ≠ .nt NT.RegularElementOmittedEnd := by
  rw [nodes]
  simp only [List.map_eq_nil_iff, List.attach_eq_nil_iff, picks_eq_nil]
  constructor
  · intro h c hc
    have := h c hc
    simpa [not_or] using this
  · intro h c hc
    have := h c hc
    simpa [not_or] using this

theorem mem_picks {ls : List Label} : ∀ {cs : Forest} {c : PNode}, c ∈ cs →
    ls.contains c.label = true → ∃ x ∈ picks ls cs, x.1 = c
  | c' :: cs, c, hm, hl => by
    unfold picks
    dsimp only
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [dite_eq_left hl]; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_picks hm hl
      split
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
      · exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

/-- Every `Node` match of a fragment gives a node of its list (sec-fragments-syntax: "its nodes
    are the `Node` matches"). -/
theorem node_mem (C : Build.Ctx) {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) {c : PNode}
    (hc : c ∈ cs) (hl : c.label = .nt NT.Node) :
    node C c (child_ok h hc) ∈ nodes C (.node n i j cs) h := by
  rw [nodes]
  obtain ⟨x, hx, rfl⟩ := mem_picks (ls := [.nt NT.Node, .nt NT.RegularElementOmittedEnd]) hc
    (by simp [hl])
  exact List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩

theorem pick_single {ls : List Label} {c : PNode} (h : hasLabel ls [c] = true) :
    (pick ls [c] h).1 = c := by
  have hc : ls.contains c.label = true := by simpa [hasLabel] using h
  unfold pick
  rw [dite_eq_left hc]

/-- svelte-window.no-content, "including white space text": the node of a `Text` match is a text
    node with the matched source text as its raw value, whatever the text (also only white space). -/
theorem text_is_node (C : Build.Ctx) {i j a b : Nat} {cs : Forest}
    (h : Ok (.node NT.Node i j [.node NT.Text a b cs])) :
    node C (.node NT.Node i j [.node NT.Text a b cs]) h =
      .text { raw := C.str a b, data := C.decoded false a b, span := ⟨a, b⟩ } := by
  rw [node]
  simp only [↓reduceDIte]
  have hp := pick_single (req_has h (by decide : nodeAlts ∈ reqs NT.Node))
  unfold need
  generalize pick nodeAlts _ _ = r at hp ⊢
  obtain ⟨c, hm, hl⟩ := r
  simp only at hp
  subst hp
  rw [inner]
  simp

/-- svelte-window.no-content, "and comments": the node of a `Comment` match is a comment node. -/
theorem comment_is_node (C : Build.Ctx) {i j a b : Nat} {cs : Forest}
    (h : Ok (.node NT.Node i j [.node NT.Comment a b cs])) :
    node C (.node NT.Node i j [.node NT.Comment a b cs]) h =
      .comment { data := C.str (a + 4) (b - 3), span := ⟨a, b⟩ } := by
  rw [node]
  simp only [↓reduceDIte]
  have hp := pick_single (req_has h (by decide : nodeAlts ∈ reqs NT.Node))
  unfold need
  generalize pick nodeAlts _ _ = r at hp ⊢
  obtain ⟨c, hm, hl⟩ := r
  simp only at hp
  subst hp
  rw [inner]
  have : ¬ NT.Comment = NT.Text := by decide
  simp [this]

/-! ## The match of a special element -/

section
variable {S : Array Nat} {X : Ext}

/-- A successful match of a nonterminal is a match of its definition, and its forest is the node
    of the nonterminal (sec-grammar-notation-goal). -/
theorem ref_inv {n i j : Nat} {Γ Γ' : SvelteSyntax.Env} {ts : Forest} {b : Expr}
    (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) (hb : grammar.rules[n]? = some b)
    (hv : grammar.hidden n = false) :
    ∃ cs Γ₁, ts = [.node n i j cs] ∧ MatchT grammar S X b i Γ (some (j, Γ₁, cs)) := by
  generalize he : Expr.ref n = e at h
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | @ref n' b' i' Γ'' r' hb' hm =>
    cases he
    rw [hb] at hb'; cases hb'
    cases r' with
    | none => simp at hr
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨hj, -, ht⟩ := hr
      subst hj
      exact ⟨p.2.2, p.2.1, by rw [ht]; simp [Grammar.node, hv], hm⟩
  | _ => cases he

theorem seq_inv {a b : Expr} {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {ts : Forest}
    (h : MatchT grammar S X (.seq a b) i Γ (some (j, Γ', ts))) :
    ∃ k Γ₁ ts₁ ts₂, MatchT grammar S X a i Γ (some (k, Γ₁, ts₁)) ∧
      MatchT grammar S X b k Γ₁ (some (j, Γ', ts₂)) ∧ ts = ts₁ ++ ts₂ := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | seqFail => cases hr
  | @seqOk _ _ _ _ k Γ₁ ts₁ r' h1 h2 =>
    cases r' with
    | none => simp at hr
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨k, Γ₁, ts₁, _, h1, h2, rfl⟩

theorem lit_inv {cps : List Nat} {ci : Bool} {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {ts : Forest}
    (h : MatchT grammar S X (.lit cps ci) i Γ (some (j, Γ', ts))) :
    litAt S ci cps i = true ∧ j = i + cps.length ∧ ts = [] ∧ Γ' = Γ := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | lit =>
    unfold litStep at hr
    split at hr
    · rename_i hl
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, hΓ, rfl⟩ := hr
      exact ⟨hl, rfl, rfl, hΓ⟩
    · simp at hr

theorem lit_none {cps : List Nat} {ci : Bool} {i : Nat} {Γ : SvelteSyntax.Env}
    (h : MatchT grammar S X (.lit cps ci) i Γ none) : litAt S ci cps i = false := by
  generalize hr : none = r at h
  cases h with
  | lit =>
    unfold litStep at hr
    split at hr
    · simp at hr
    · rename_i hl; simpa using hl

/-- Whether an expression is a choice between nonterminals, as the definition of `SpecialElement`
    is (sec-special-elements-syntax-grammar). -/
def isRefChoice : Expr → Bool
  | .ref n => !grammar.hidden n && n < grammar.rules.size
  | .choice a b => isRefChoice a && isRefChoice b
  | _ => false

theorem refChoice_inv {e : Expr} : isRefChoice e = true → ∀ {i j : Nat} {Γ Γ' : SvelteSyntax.Env}
    {ts : Forest}, MatchT grammar S X e i Γ (some (j, Γ', ts)) →
    ∃ n Γ₁, grammar.hidden n = false ∧ MatchT grammar S X (.ref n) i Γ (some (j, Γ₁, ts)) := by
  induction e with
  | ref n =>
    intro h i j Γ Γ' ts hm
    simp only [isRefChoice, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨n, Γ', h.1, hm⟩
  | choice a b iha ihb =>
    intro h i j Γ Γ' ts hm
    simp only [isRefChoice, Bool.and_eq_true] at h
    cases hm with
    | choiceOk hm => exact iha h.1 hm
    | choiceNext _ hm => exact ihb h.2 hm
  | _ => intro h; cases h

/-- A `Fragment` has no `Node` exactly when it is empty: a `Node` never matches the empty text
    (sec-fragments-syntax, sec-grammar-notation-well-formedness condition 3). -/
theorem fragment_empty_iff (hX : ExtSound External.mayBeEmpty S X) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} {ts : Forest}
    (h : MatchT grammar S X (.star (.ref NT.Node)) i Γ (some (j, Γ', ts))) :
    (∀ c ∈ ts, c.label ≠ .nt NT.Node ∧ c.label ≠ .nt NT.RegularElementOmittedEnd) ↔ j = i := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | starDone => cases hr; simp
  | @starStep _ _ _ k Γ₁ ts₁ r' h1 h2 =>
    cases r' with
    | none => simp at hr
    | some p =>
      obtain ⟨j', Γ'', ts'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      have hn : ¬ Nullable grammar External.mayBeEmpty (.ref NT.Node) :=
        (grammar_wellFormed.noNullableRepetition NT.Fragment (.star (.ref NT.Node))
          (by decide +kernel)).1
      have hm1 := h1.toMatch
      have hle := Match.le hX hm1 rfl
      have hne : k ≠ i := by rintro rfl; exact hn (Match.nullable hX hm1 rfl)
      have hle2 := Match.le hX h2.toMatch rfl
      obtain ⟨cs, rfl⟩ := MatchT.ref_forest h1 (by decide +kernel) rfl
      constructor
      · intro h; exact absurd rfl (h _ List.mem_cons_self).1
      · intro h; omega

/-! ## The content of a childless special element -/

/-- The definition of `SpecialElementTag` in the generated grammar: `"<" $tag:ElementName StartTag
    ("/>" / ">" Fragment EndTag)` (sec-special-elements-syntax-grammar). -/
theorem tag_rule : grammar.rules[NT.SpecialElementTag]? = some
    (.seq (.lit [60] false) (.seq (.capture 0 (.ref NT.ElementName)) (.seq (.ref NT.StartTag)
      (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref NT.Fragment) (.ref NT.EndTag))))))) := by
  decide +kernel

/-- `SpecialElement` is defined as a choice between nonterminals
    (sec-special-elements-syntax-grammar). -/
theorem special_rule :
    ∃ b, grammar.rules[NT.SpecialElement]? = some b ∧ isRefChoice b = true := by
  have h : (grammar.rules[NT.SpecialElement]?).any isRefChoice = true := by decide +kernel
  exact Option.any_eq_true _ _ |>.mp h

/-- The nonterminal of each special element is a lookahead for its tag name and a
    `SpecialElementTag` (sec-special-elements-syntax-grammar). -/
theorem kind_rule (kn : Nat) (h : kn ∈ [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument,
    NT.SvelteBody, NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf,
    NT.SvelteFragment, NT.SpecialElementUnknown]) :
    ∃ e, grammar.rules[kn]? = some (.seq (.and e) (.ref NT.SpecialElementTag)) := by
  have key : ∀ m ∈ [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody,
      NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf, NT.SvelteFragment,
      NT.SpecialElementUnknown], (match grammar.rules[m]? with
        | some (.seq (.and _) (.ref n)) => n == NT.SpecialElementTag
        | _ => false) = true := by decide +kernel
  have := key kn h
  split at this
  · rename_i e n hr
    rw [beq_iff_eq] at this
    subst this
    exact ⟨e, hr⟩
  · cases this

theorem and_inv {e : Expr} {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {ts : Forest}
    (h : MatchT grammar S X (.and e) i Γ (some (j, Γ', ts))) : j = i ∧ ts = [] ∧ Γ' = Γ := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | @and _ _ _ r' _ =>
    cases r' with
    | none => simp at hr
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨hr.1, hr.2.2, hr.2.1⟩

/-- What the content of an element written with a `SpecialElementTag` from `i` to `j` is in the
    source text (svelte-window.no-content). The parts of the element are the ones of the grammar,
    one after the other from `i`: `<`, the tag name up to `s`, the start tag up to `a`; then either
    `/>`, which ends the element, or `>`, the `Fragment` from `a + 1` to `b` and the end tag from
    `b` to `j`. (Match is deterministic, so `s`, `a` and `b` are those of this element.) The list of
    the nodes of the content is empty in the first case, and in the second case exactly when
    `b = a + 1`, that is when `</` comes immediately after the `>`. -/
def ContentOf (S : Array Nat) (X : Ext) (i : Nat) (Γ : SvelteSyntax.Env) (j : Nat)
    (ns : List Node) : Prop :=
  ∃ s a Γ₁ Γ₂, litAt S false (stringToCps "<") i = true ∧
    Match grammar S X (.capture 0 (.ref NT.ElementName)) (i + 1) Γ (some (s, Γ₁)) ∧
    Match grammar S X (.ref NT.StartTag) s Γ₁ (some (a, Γ₂)) ∧
    ((litAt S false (stringToCps "/>") a = true ∧ j = a + 2 ∧ ns = []) ∨
      ∃ b Γ₃ Γ₄, litAt S false (stringToCps ">") a = true ∧
        Match grammar S X (.ref NT.Fragment) (a + 1) Γ₂ (some (b, Γ₃)) ∧
        Match grammar S X (.ref NT.EndTag) b Γ₃ (some (j, Γ₄)) ∧
        litAt S false (stringToCps "</") b = true ∧ (ns = [] ↔ b = a + 1))

/-- `ContentOf` determines whether the content is empty: two lists of nodes for the same element
    are both empty or both not (svelte-window.no-content). -/
theorem contentOf_unique {i j j' : Nat} {Γ : SvelteSyntax.Env} {ns ns' : List Node}
    (h : ContentOf S X i Γ j ns) (h' : ContentOf S X i Γ j' ns') : j = j' ∧ (ns = [] ↔ ns' = []) := by
  obtain ⟨s, a, Γ₁, Γ₂, -, h1, h2, h3⟩ := h
  obtain ⟨s', a', Γ₁', Γ₂', -, h1', h2', h3'⟩ := h'
  cases h1.det h1'
  cases h2.det h2'
  have no : litAt S false (stringToCps "/>") a = true → litAt S false (stringToCps ">") a = true →
      False := by
    intro x y
    have e1 : stringToCps "/>" = [47, 62] := by decide
    have e2 : stringToCps ">" = [62] := by decide
    rw [e1] at x; rw [e2] at y
    simp only [litAt] at x y
    split at x <;> simp_all
  rcases h3 with ⟨x, rfl, rfl⟩ | ⟨b, Γ₃, Γ₄, x, h4, h5, -, h6⟩ <;>
    rcases h3' with ⟨x', rfl, rfl⟩ | ⟨b', Γ₃', Γ₄', x', h4', h5', -, h6'⟩
  · simp
  · exact (no x x').elim
  · exact (no x' x).elim
  · cases h4.det h4'
    cases h5.det h5'
    exact ⟨rfl, h6.trans h6'.symm⟩

/-- The construction keeps the form that it is given. -/
theorem tagged_form (C : Build.Ctx) {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {t : PNode} (h : Ok t)
    (form : ElementForm)
    (hm : MatchT grammar C.S X (.ref NT.SpecialElementTag) i Γ (some (j, Γ', [t]))) :
    (tagged C t h form).form = form := by
  obtain ⟨cs, ht⟩ := MatchT.ref_forest hm (by decide +kernel) rfl
  cases ht
  rw [tagged]
  dsimp only
  repeat' split
  all_goals rfl

theorem tagged_content (C : Build.Ctx) (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} {t : PNode} (h : Ok t) (k : SpecialKind)
    (hm : MatchT grammar C.S X (.ref NT.SpecialElementTag) i Γ (some (j, Γ', [t]))) :
    (tagged C t h (.special k)).form = .special k ∧
      ContentOf C.S X i Γ j (tagged C t h (.special k)).children := by
  obtain ⟨cs, Γ₀, ht, m0⟩ := ref_inv hm tag_rule (by decide +kernel)
  obtain ⟨a0, Γ1, ts1, ts2, h1, m1, rfl⟩ := seq_inv m0
  obtain ⟨hlt, rfl, rfl, rfl⟩ := lit_inv h1
  obtain ⟨s, Γ2, ts3, ts4, h2, m2, rfl⟩ := seq_inv m1
  have h2' : ∃ ncs, ts3 = [.node NT.ElementName (i + [60].length) s ncs] := by
    generalize hr : some (s, Γ2, ts3) = r at h2
    cases h2 with
    | @capture _ _ _ _ r' h2 =>
      cases r' with
      | none => simp at hr
      | some p =>
        obtain ⟨s', Γs, tss⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -, rfl⟩ := hr
        exact MatchT.ref_forest h2 (by decide +kernel) rfl
  obtain ⟨ncs, rfl⟩ := h2'
  have hlt : litAt C.S false (stringToCps "<") i = true := by
    have e : ([60] : List Nat) = stringToCps "<" := by decide
    rw [← e]; exact hlt
  obtain ⟨a, Γ3, ts5, ts6, h3, m3, rfl⟩ := seq_inv m2
  obtain ⟨scs, rfl⟩ := MatchT.ref_forest h3 (by decide +kernel) rfl
  cases ht
  have hs : ∀ cs' : Forest, pick? [.nt NT.StartTag]
      ([] ++ ([.node NT.ElementName (i + [60].length) s ncs] ++ ([.node NT.StartTag s a scs] ++ cs')))
      = some ⟨.node NT.StartTag s a scs, by simp, rfl⟩ := by
    intro cs'; rfl
  have hn : ∀ cs' : Forest, pick? [.nt NT.ElementName]
      ([] ++ ([.node NT.ElementName (i + [60].length) s ncs] ++ ([.node NT.StartTag s a scs] ++ cs')))
      = some ⟨.node NT.ElementName (i + [60].length) s ncs, by simp, rfl⟩ := by
    intro cs'; rfl
  have hreg : ((ElementForm.special k) == .regular) = false := rfl
  have e1 : ([47, 62] : List Nat) = stringToCps "/>" := by decide
  have e2 : ([62] : List Nat) = stringToCps ">" := by decide
  have e3 : ([60, 47] : List Nat) = stringToCps "</" := by decide
  cases m3 with
  | choiceOk m4 =>
    obtain ⟨hl, rfl, rfl, -⟩ := lit_inv m4
    have hsw : C.startsWith a "/>" = true := by unfold Build.Ctx.startsWith; rw [← e1]; exact hl
    rw [tagged]
    simp only [hn, hs, PNode.stop, hsw, ite_true]
    exact ⟨trivial, s, a, Γ2, Γ3, hlt, h2.toMatch, h3.toMatch, .inl ⟨by rw [← e1]; exact hl, rfl, rfl⟩⟩
  | choiceNext hno m4 =>
    have hl0 := lit_none hno
    obtain ⟨c0, Γ4, ts7, ts8, h4, m5, rfl⟩ := seq_inv m4
    obtain ⟨hgt, rfl, rfl, rfl⟩ := lit_inv h4
    obtain ⟨b, Γ5, ts9, ts10, h5, h6, rfl⟩ := seq_inv m5
    obtain ⟨fcs, Γ6, rfl, h5'⟩ := ref_inv h5
      (b := .star (.ref NT.Node)) (by decide +kernel) (by decide +kernel)
    obtain ⟨ecs, Γ7, rfl, h6'⟩ := ref_inv h6
      (b := .seq (.lit [60, 47] false) (.seq (.backref 0) (.seq (.ref 0) (.lit [62] false))))
      (by decide +kernel) (by decide +kernel)
    have hsw : C.startsWith a "/>" = false := by unfold Build.Ctx.startsWith; rw [← e1]; exact hl0
    obtain ⟨c1, Γ8, ts11, ts12, h7, h8, -⟩ := seq_inv h6'
    obtain ⟨hend, rfl, -⟩ := lit_inv h7
    rw [tagged]
    simp only [hn, hs, PNode.stop, hsw, hreg, Bool.false_and, ite_false, Bool.false_eq_true]
    refine ⟨trivial, s, a, Γ2, _, hlt, h2.toMatch, h3.toMatch, .inr ⟨b, Γ5, _, by rw [← e2]; exact hgt,
      h5.toMatch, h6.toMatch, by rw [← e3]; exact hend, ?_⟩⟩
    · rw [content]
      have hf : pick? contentAlts
          ([] ++ ([.node NT.ElementName (i + [60].length) s ncs] ++ ([.node NT.StartTag s a scs] ++
            ([] ++ ([.node NT.Fragment (a + [62].length) b fcs] ++ [.node NT.EndTag b j ecs])))))
          = some ⟨.node NT.Fragment (a + [62].length) b fcs, by simp, rfl⟩ := rfl
      simp only [hf]
      rw [nodes_eq_nil, fragment_empty_iff hX h5']
      simp

/-- **svelte-window.no-content, svelte-document.no-content, svelte-body.no-content, on the source
    text**: for every source text and every match of `SpecialElement` in it, if the element that the
    construction gives has a special form other than an unknown one, its content list is empty
    exactly when it is written with `/>` or its end tag comes immediately after its start tag
    (`<svelte:window></svelte:window>`); so any text between them, also one white space, and any
    comment make it not empty (`ContentOf`). -/
theorem special_content (C : Build.Ctx) (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} {t : PNode} (h : Ok t)
    (hm : MatchT grammar C.S X (.ref NT.SpecialElement) i Γ (some (j, Γ', [t])))
    {k : SpecialKind} (hk : k ≠ .unknown) (hf : (element C t h).form = .special k) :
    ContentOf C.S X i Γ j (element C t h).children := by
  obtain ⟨cs, Γ₀, ht, m0⟩ := ref_inv hm special_rule.choose_spec.1 (by decide +kernel)
  obtain ⟨kn, Γ1, hvis, m1⟩ := refChoice_inv special_rule.choose_spec.2 m0
  obtain ⟨kcs, rfl⟩ := MatchT.ref_forest m1 hvis rfl
  cases ht
  have hpick := pick_single (req_has h (by decide : specialAlts ∈ reqs NT.SpecialElement))
  have h0 : ¬ NT.SpecialElement = NT.SvelteOptionsElement := by decide
  rw [element] at hf ⊢
  simp only [h0, dite_false, dite_true] at hf ⊢
  unfold need at hf ⊢
  generalize pick specialAlts _ _ = r at hpick hf ⊢
  obtain ⟨c, hcm, hcl⟩ := r
  simp only at hpick
  subst hpick
  simp only at hf ⊢
  split at hf
  · rename_i hkn
    rw [dite_eq_left hkn]
    obtain ⟨e, hr⟩ := kind_rule kn hkn
    obtain ⟨kcs', Γ2, hcs, m2⟩ := ref_inv m1 hr hvis
    cases hcs
    obtain ⟨l, Γ3, ts1, ts2, m3, m4, rfl⟩ := seq_inv m2
    obtain ⟨rfl, rfl, rfl⟩ := and_inv m3
    obtain ⟨tcs, rfl⟩ := MatchT.ref_forest m4 (by decide +kernel) rfl
    have hpt := pick_single (ls := [.nt NT.SpecialElementTag])
      (c := .node NT.SpecialElementTag l j tcs) rfl
    have key : ∀ (t : PNode) (h : Ok t), t = .node NT.SpecialElementTag l j tcs →
        ContentOf C.S X l Γ3 j (tagged C t h (.special (specialKind kn))).children := by
      rintro _ h rfl; exact (tagged_content C hX h _ m4).2
    exact key _ _ hpt
  · rename_i hkn
    rw [dite_eq_right hkn]
    exact absurd (ElementForm.special.inj hf).symm hk

/-! ## The form of a special element and its tag name -/

/-- The tag names of the special elements (sec-special-elements-syntax-grammar). -/
def specialName : SpecialKind → String
  | .head => "svelte:head"
  | .window => "svelte:window"
  | .document => "svelte:document"
  | .body => "svelte:body"
  | .element => "svelte:element"
  | .boundary => "svelte:boundary"
  | .component => "svelte:component"
  | .self => "svelte:self"
  | .fragment => "svelte:fragment"
  | .unknown => ""

/-- The source text at `i` starts with `<`, the tag name `name`, compared case-sensitively, and the
    end of a tag name (sec-special-elements-syntax-grammar). -/
def NamedAt (S : Array Nat) (X : Ext) (i : Nat) (Γ : SvelteSyntax.Env) (name : String) : Prop :=
  litAt S false (stringToCps ("<" ++ name)) i = true ∧
    ∃ r, Match grammar S X (.ref NT.ElementNameEnd) (i + (stringToCps ("<" ++ name)).length) Γ
      (some r)

/-- The nonterminals of the special elements with a known tag name, in the order of the definition of
    `SpecialElement` (sec-special-elements-syntax-grammar). -/
def knownNts : List Nat := [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody,
  NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf, NT.SvelteFragment]

/-- The definitions of these nonterminals (sec-special-elements-syntax-grammar). -/
theorem known_rule : ∀ n ∈ knownNts, grammar.rules[n]? = some (.seq (.and (.seq
    (.lit (stringToCps ("<" ++ specialName (specialKind n))) false) (.ref NT.ElementNameEnd)))
    (.ref NT.SpecialElementTag)) := by
  decide +kernel

/-- Every special form other than the unknown one has its nonterminal. -/
theorem known_kind {k : SpecialKind} (hk : k ≠ .unknown) : ∃ n ∈ knownNts, specialKind n = k := by
  cases k <;> first | exact absurd rfl hk | decide

/-- The nonterminals of a choice between nonterminals, in order. -/
def refsOf : Expr → List Nat
  | .ref n => [n]
  | .choice a b => refsOf a ++ refsOf b
  | _ => []

theorem refsOf_none {e : Expr} : isRefChoice e = true → ∀ {i : Nat} {Γ : SvelteSyntax.Env},
    MatchT grammar S X e i Γ none → ∀ m ∈ refsOf e, MatchT grammar S X (.ref m) i Γ none := by
  induction e with
  | ref n =>
    intro _ i Γ hm m hmem
    rw [List.mem_singleton.mp hmem]; exact hm
  | choice a b iha ihb =>
    intro h i Γ hm m hmem
    simp only [isRefChoice, Bool.and_eq_true] at h
    generalize hr : (none : Option (Nat × SvelteSyntax.Env × Forest)) = r at hm
    cases hm with
    | choiceOk => cases hr
    | choiceNext h1 h2 =>
      subst hr
      exact (List.mem_append.mp hmem).elim (iha h.1 h1 m) (ihb h.2 h2 m)
  | _ => intro h; cases h

/-- An ordered choice between nonterminals takes the first that matches: those before it fail
    (sec-match). -/
theorem refsOf_first {e : Expr} : isRefChoice e = true → ∀ {i j : Nat} {Γ Γ' : SvelteSyntax.Env}
    {ts : Forest}, MatchT grammar S X e i Γ (some (j, Γ', ts)) →
    ∃ pre n post, refsOf e = pre ++ n :: post ∧ grammar.hidden n = false ∧
      MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts)) ∧
      ∀ m ∈ pre, MatchT grammar S X (.ref m) i Γ none := by
  induction e with
  | ref n =>
    intro h i j Γ Γ' ts hm
    simp only [isRefChoice, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨[], n, [], rfl, h.1, hm, by simp⟩
  | choice a b iha ihb =>
    intro h i j Γ Γ' ts hm
    simp only [isRefChoice, Bool.and_eq_true] at h
    cases hm with
    | choiceOk hm =>
      obtain ⟨pre, n, post, he, hv, h1, h2⟩ := iha h.1 hm
      exact ⟨pre, n, post ++ refsOf b, by simp [refsOf, he], hv, h1, h2⟩
    | choiceNext h0 hm =>
      obtain ⟨pre, n, post, he, hv, h1, h2⟩ := ihb h.2 hm
      refine ⟨refsOf a ++ pre, n, post, by simp [refsOf, he], hv, h1, ?_⟩
      intro m hmem
      exact (List.mem_append.mp hmem).elim (refsOf_none h.1 h0 m) (h2 m)
  | _ => intro h; cases h

/-- The definition of `SpecialElement` (sec-special-elements-syntax-grammar): the known tag names
    first, then `SpecialElementUnknown`. -/
theorem special_refs : ∃ b, grammar.rules[NT.SpecialElement]? = some b ∧ isRefChoice b = true ∧
    refsOf b = knownNts ++ [NT.SpecialElementUnknown] := by
  have h : (grammar.rules[NT.SpecialElement]?).any (fun b => isRefChoice b &&
      refsOf b == knownNts ++ [NT.SpecialElementUnknown]) = true := by decide +kernel
  obtain ⟨b, hb, h⟩ := (Option.any_eq_true _ _).mp h
  have h := Bool.and_eq_true_iff.mp h
  exact ⟨b, hb, h.1, beq_iff_eq.mp h.2⟩

/-- Two literals at one position agree as far as both go (sec-match). -/
theorem litAt_agree : ∀ {a b : List Nat} {i : Nat}, litAt S false a i = true →
    litAt S false b i = true → (a.zip b).all (fun p => p.1 == p.2) = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | x :: a, y :: b, i, h, h' => by
    simp only [litAt] at h h'
    cases hs : S[i]? with
    | none => simp [hs] at h
    | some d =>
      rw [hs] at h h'
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h h'
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq]
      exact ⟨h.1.symm.trans h'.1, litAt_agree h.2 h'.2⟩

/-- At most one special tag name is written at a position. -/
theorem namedAt_unique {i : Nat} {Γ : SvelteSyntax.Env} {k k' : SpecialKind} (hk : k ≠ .unknown)
    (hk' : k' ≠ .unknown) (h : NamedAt S X i Γ (specialName k))
    (h' : NamedAt S X i Γ (specialName k')) : k = k' := by
  have := litAt_agree h.1 h'.1
  cases k <;> cases k' <;> first | rfl | exact absurd rfl hk | exact absurd rfl hk' |
    exact absurd this (by decide)

/-- The nonterminal of a known tag name matches exactly when that name is written and a
    `SpecialElementTag` matches. -/
theorem known_match {n i : Nat} {Γ : SvelteSyntax.Env} (hn : n ∈ knownNts) :
    (∀ {p}, MatchT grammar S X (.ref n) i Γ (some p) → NamedAt S X i Γ (specialName (specialKind n)))
      ∧ (MatchT grammar S X (.ref n) i Γ none → ∀ {p},
        MatchT grammar S X (.ref NT.SpecialElementTag) i Γ (some p) →
        ¬ NamedAt S X i Γ (specialName (specialKind n))) := by
  have hr := known_rule n hn
  constructor
  · rintro ⟨j, Γ', ts⟩ h
    have hv : grammar.hidden n = false := by
      have : ∀ n ∈ knownNts, grammar.hidden n = false := by decide +kernel
      exact this n hn
    obtain ⟨cs, Γ₁, -, h⟩ := ref_inv h hr hv
    obtain ⟨l, Γ₂, ts₁, ts₂, h1, -, -⟩ := seq_inv h
    generalize he : some (l, Γ₂, ts₁) = r at h1
    cases h1 with
    | @and _ _ _ r' h1 =>
      cases r' with
      | none => simp at he
      | some p =>
        obtain ⟨j2, Γ3, ts3⟩ := p
        obtain ⟨m, Γ4, ts4, ts5, h2, h3, -⟩ := seq_inv h1
        obtain ⟨hl, rfl, -, rfl⟩ := lit_inv h2
        exact ⟨hl, _, h3.toMatch⟩
  · intro h p hp hnm
    obtain ⟨hl, r, hm⟩ := hnm
    obtain ⟨r', hm, hs⟩ := hm.toMatchT
    cases r' with
    | none => cases hs
    | some q =>
      have hlit : MatchT grammar S X (.lit (stringToCps ("<" ++ specialName (specialKind n))) false)
          i Γ (some (i + (stringToCps ("<" ++ specialName (specialKind n))).length, Γ, [])) := by
        have := MatchT.lit (g := grammar) (S := S) (X := X)
          (cps := stringToCps ("<" ++ specialName (specialKind n))) (ci := false) (i := i) (Γ := Γ)
        simpa [litStep, hl] using this
      have h1 := MatchT.ref hr (MatchT.seqOk (MatchT.and (MatchT.seqOk hlit hm)) hp)
      cases h.det h1

/-- **The form of a special element is given by its tag name** (sec-special-elements-syntax-grammar,
    "matched case-sensitively"): the element constructed from a match of `SpecialElement` is a
    `svelte:window` for the requirements of this package exactly when the source text of the match
    starts with `<svelte:window` and the end of a tag name; the same for every other `k`. -/
theorem special_form (C : Build.Ctx) {i j : Nat} {Γ Γ' : SvelteSyntax.Env} {t : PNode} (h : Ok t)
    (hm : MatchT grammar C.S X (.ref NT.SpecialElement) i Γ (some (j, Γ', [t])))
    {k : SpecialKind} (hk : k ≠ .unknown) :
    (element C t h).form = .special k ↔ NamedAt C.S X i Γ (specialName k) := by
  obtain ⟨b, hb, hc, hrefs⟩ := special_refs
  obtain ⟨cs, Γ₀, ht, m0⟩ := ref_inv hm hb (by decide +kernel)
  obtain ⟨pre, kn, post, hsplit, hvis, m1, hpre⟩ := refsOf_first hc m0
  rw [hrefs] at hsplit
  obtain ⟨kcs, rfl⟩ := MatchT.ref_forest m1 hvis rfl
  cases ht
  have hkn : kn ∈ knownNts ++ [NT.SpecialElementUnknown] := by rw [hsplit]; simp
  -- the form is that of the nonterminal
  have hform : (element C (.node NT.SpecialElement i j [.node kn i j kcs]) h).form =
      .special (specialKind kn) := by
    have hpick := pick_single (req_has h (by decide : specialAlts ∈ reqs NT.SpecialElement))
    have h0 : ¬ NT.SpecialElement = NT.SvelteOptionsElement := by decide
    rw [element]
    simp only [h0, dite_false, dite_true]
    unfold need
    generalize pick specialAlts _ _ = r at hpick ⊢
    obtain ⟨c, hcm, hcl⟩ := r
    simp only at hpick
    subst hpick
    simp only
    split
    · rename_i hkn'
      obtain ⟨e, hr⟩ := kind_rule kn hkn'
      obtain ⟨kcs', Γ2, hcs, m2⟩ := ref_inv m1 hr hvis
      cases hcs
      obtain ⟨l, Γ3, ts1, ts2, m3, m4, rfl⟩ := seq_inv m2
      obtain ⟨rfl, rfl, rfl⟩ := and_inv m3
      obtain ⟨tcs, rfl⟩ := MatchT.ref_forest m4 (by decide +kernel) rfl
      have hpt := pick_single (ls := [.nt NT.SpecialElementTag])
        (c := .node NT.SpecialElementTag l j tcs) rfl
      have key : ∀ (t : PNode) (h : Ok t), t = .node NT.SpecialElementTag l j tcs →
          (tagged C t h (.special (specialKind kn))).form = .special (specialKind kn) := by
        rintro _ h rfl; exact tagged_form C h _ m4
      exact key _ _ hpt
    · rename_i hkn'
      exact absurd (by simpa [knownNts] using hkn) hkn'
  rw [hform]
  rcases List.mem_append.mp hkn with hkn | hkn
  · -- a known tag name
    have hname := (known_match hkn).1 m1
    have hne : specialKind kn ≠ .unknown := by
      have : ∀ n ∈ knownNts, specialKind n ≠ .unknown := by decide
      exact this kn hkn
    constructor
    · intro hf; cases hf; exact hname
    · intro hf; rw [namedAt_unique hne hk hname hf]
  · -- an unknown one: the nonterminals of the known ones fail
    rw [List.mem_singleton] at hkn
    subst hkn
    constructor
    · intro hf; exact absurd (ElementForm.special.inj hf).symm hk
    · intro hf
      exfalso
      obtain ⟨n, hn, rfl⟩ := known_kind hk
      have hmem : n ∈ pre := by
        have hnot : NT.SpecialElementUnknown ∉ knownNts := by decide
        rcases List.append_eq_append_iff.mp hsplit with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
        · rw [h1]; exact List.mem_append_left _ hn
        · cases bs with
          | nil => rw [List.append_nil] at h1; exact h1 ▸ hn
          | cons b bs =>
            rw [List.cons_append] at h2
            exact absurd (by rw [h1, (List.cons.inj h2).1]; simp) hnot
      obtain ⟨e, hr⟩ := kind_rule NT.SpecialElementUnknown (by decide)
      obtain ⟨kcs', Γ2, -, m2⟩ := ref_inv m1 hr hvis
      obtain ⟨l, Γ3, ts1, ts2, m3, m4, -⟩ := seq_inv m2
      obtain ⟨rfl, -, rfl⟩ := and_inv m3
      exact (known_match hn).2 (hpre n hmem) m4 hf

end

end SvelteStatic.Pkg16SpecialElements01
