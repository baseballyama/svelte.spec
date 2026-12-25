/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the template tags `{@html}`,
  `{@render}`, `{@const}` and `{@debug}` and the snippet block (html-tag.syntax, render.syntax,
  const.syntax, debug.syntax, snippet.syntax) are accepted.

  For each construct, `..._iff` says which texts its production matches (`Form`), and
  `..._accepted` that such a text is accepted where it stands (`Reads`). The declaration tag, whose
  form depends on ExternalLexicalDeclaration, is in `Pkg10TemplateTags01Decl.lean`.
-/
import SvelteSyntax.Pkg10TemplateTags01

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01

/-! ## What it means that a construct is accepted -/

/-- One item of the top level of a component (sec-component-syntax): the operand of the repetition
    in the generated production of `Component`. -/
def topItem : Expr := match rule6 with | .star e => e | e => e

/-- The nonterminals whose match is a list of nodes (sec-fragments-syntax,
    sec-implicitly-closed-elements): `Fragment` and the contents of the elements that a start tag
    can close. -/
def contents : List Nat :=
  [NT.Fragment, NT.RegularElementLiContent, NT.RegularElementDtContent, NT.RegularElementPContent,
   NT.RegularElementRtContent, NT.RegularElementOptgroupContent, NT.RegularElementOptionContent,
   NT.RegularElementTbodyContent, NT.RegularElementTfootContent, NT.RegularElementTrContent,
   NT.RegularElementTdContent]

/-- **The text from `i` to `j` is accepted where it stands, as a node with the parse trees `F`**
    (sec-fragments-syntax, sec-component-syntax), in the environment `Γ`:

    * `Node` matches exactly this text, with the parse trees `F`;
    * `Fragment` and every other content of an element has at `i` exactly the results that it has
      at `j`, so after the text it continues there and does not fail because of it;
    * the same holds for the items of the top level of a component. -/
structure Reads (S : Array Nat) (X : Ext) (Γ : Env) (i j : Nat) (F : Forest) : Prop where
  node : MatchT grammar S X (.ref NT.Node) i Γ (some (j, Γ, [.node NT.Node i j F]))
  content : ∀ n ∈ contents, ∀ r,
    Match grammar S X (.ref n) i Γ r ↔ Match grammar S X (.ref n) j Γ r
  top : ∀ r, Match grammar S X (.star topItem) i Γ r ↔ Match grammar S X (.star topItem) j Γ r

/-- The top level of the component comes to the position `i` (sec-component-syntax): the items
    before `i` were matched, one after the other, from the start of the source text. -/
inductive Reached (S : Array Nat) (X : Ext) : Nat → Prop where
  | start : Reached S X 0
  | step {i j : Nat} : Reached S X i → Match grammar S X topItem i [] (some (j, [])) → Reached S X j

/-- The rest of the source text from `j` is matched by the top level of the component up to its
    end (sec-component-syntax, notation.grammar.whole-input). -/
def RestMatches (S : Array Nat) (X : Ext) (j : Nat) : Prop :=
  ∃ Γ, Match grammar S X (.star topItem) j [] (some (S.size, Γ))

section
variable {S : Array Nat} {X : Ext} {Γ Γ' : Env}

/-- A repetition after one more match of its operand (sec-match step 10). -/
theorem star_step {e : Expr} {i j : Nat} (h : Match grammar S X e i Γ (some (j, Γ)))
    (r : Option (Nat × Env)) :
    Match grammar S X (.star e) i Γ r ↔ Match grammar S X (.star e) j Γ r := by
  constructor
  · intro h'
    cases h' with
    | starDone h0 => cases h0.det h
    | starStep h1 h2 => cases h1.det h; exact h2
  · exact .starStep h

/-- A nonterminal whose definition is a repetition (sec-match steps 3 and 10). -/
theorem ref_star_step {n : Nat} {e : Expr} (hb : grammar.rules[n]? = some (.star e)) {i j : Nat}
    (h : Match grammar S X e i Γ (some (j, Γ))) (r : Option (Nat × Env)) :
    Match grammar S X (.ref n) i Γ r ↔ Match grammar S X (.ref n) j Γ r := by
  have key : ∀ a b, (∀ r, Match grammar S X (.star e) a Γ r ↔ Match grammar S X (.star e) b Γ r) →
      Match grammar S X (.ref n) a Γ r → Match grammar S X (.ref n) b Γ r := by
    intro a b hab h'
    generalize he : Expr.ref n = x at h'
    cases h' with
    | ref hb' hm =>
      cases he
      rw [hb] at hb'; cases hb'
      exact .ref hb ((hab _).mp hm)
    | _ => cases he
  exact ⟨key i j (star_step h), key j i fun r => (star_step h r).symm⟩

theorem component_rule : grammar.rules[NT.Component]? = some (.star topItem) := by decide +kernel

/-- The contents of the elements that a start tag can close: before each node, no such start tag
    and no element with an omitted end tag (sec-implicitly-closed-elements). -/
theorem content_rule : ∀ n ∈ contents, grammar.rules[n]? = some (.star (.ref NT.Node)) ∨
    ∃ c, noStart 123 4 (.ref c) = true ∧ grammar.rules[n]? = some (.star (.seq (.not (.ref c))
      (.seq (.star (.ref NT.RegularElementOmittedEnd)) (.ref NT.Node)))) := by
  intro n hn
  simp only [contents, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inr ⟨NT.RegularElementClosedByLi, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByDt, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByP, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByRt, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByOptgroup, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByOption, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByTbody, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByTfoot, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByTr, by decide +kernel, by decide +kernel⟩
  · exact .inr ⟨NT.RegularElementClosedByTd, by decide +kernel, by decide +kernel⟩

/-- At a `{`, an item of the top level is a node: neither a `script` nor a `style` element
    (sec-component-syntax). -/
theorem topItem_node {i j : Nat} (hi : S[i]? = some 123)
    (h : Match grammar S X (.ref NT.Node) i Γ (some (j, Γ))) :
    Match grammar S X topItem i Γ (some (j, Γ)) := by
  have e : topItem = .choice (.ref NT.ScriptElement) (.choice (.ref NT.StyleElement)
      (.seq (.not (.ref NT.ComponentRawTextStart)) (.ref NT.Node))) := by decide +kernel
  rw [e]
  refine .choiceNext (noStart_sound hi 4 _ _ (by decide +kernel))
    (.choiceNext (noStart_sound hi 4 _ _ (by decide +kernel)) (.seqOk (j := i) (Γ₁ := Γ) ?_ h))
  exact Match.not (noStart_sound hi 4 _ _ (by decide +kernel) : Match grammar S X _ i Γ none)

/-- **A node that begins with `{` is accepted in every content and at the top level**
    (sec-fragments-syntax, sec-implicitly-closed-elements, sec-component-syntax). -/
theorem reads_of_node {i j : Nat} {F : Forest} (hi : S[i]? = some 123)
    (h : MatchT grammar S X (.ref NT.Node) i Γ (some (j, Γ, [.node NT.Node i j F]))) :
    Reads S X Γ i j F := by
  have hm : Match grammar S X (.ref NT.Node) i Γ (some (j, Γ)) := h.toMatch
  refine ⟨h, fun n hn r => ?_, star_step (topItem_node hi hm)⟩
  rcases content_rule n hn with hb | ⟨c, hc, hb⟩
  · exact ref_star_step hb hm r
  · refine ref_star_step hb (.seqOk (j := i) (Γ₁ := Γ) ?_ (.seqOk (j := i) (Γ₁ := Γ) ?_ hm)) r
    · exact Match.not (noStart_sound hi 4 _ _ hc : Match grammar S X _ i Γ none)
    · exact .starDone (noStart_sound hi 4 _ _ (by decide +kernel))

/-- The match of `Component` is the repetition of its items (sec-match step 3). -/
theorem component_iff (S : Array Nat) (X : Ext) (j : Nat) :
    (∃ Γ, Match grammar S X (.ref goal) 0 [] (some (j, Γ))) ↔
      ∃ Γ, Match grammar S X (.star topItem) 0 [] (some (j, Γ)) := by
  constructor
  · rintro ⟨Γ, h⟩
    generalize he : Expr.ref goal = e at h
    generalize hr : some (j, Γ) = r at h
    cases h with
    | @ref _ _ _ _ r hb hm =>
      cases he
      rw [show grammar.rules[goal]? = some (.star topItem) from component_rule] at hb
      cases hb
      cases r with
      | none => cases hr
      | some q => cases hr; exact ⟨_, hm⟩
    | _ => cases he
  · rintro ⟨Γ, h⟩
    exact ⟨[], Match.ref (r := some (j, Γ)) component_rule h⟩

/-- From a position that the top level comes to, the match of the rest decides the match of the
    component (sec-component-syntax). -/
theorem Reached.iff {i : Nat} (h : Reached S X i) (r : Option (Nat × Env)) :
    Match grammar S X (.star topItem) 0 [] r ↔ Match grammar S X (.star topItem) i [] r := by
  induction h with
  | start => rfl
  | step _ hm ih => exact ih.trans (star_step hm r)

/-- After an accepted construct, the top level comes to its end (sec-component-syntax). -/
theorem Reached.reads {i j : Nat} {F : Forest} (h : Reached S X i) (hi : S[i]? = some 123)
    (hr : Reads S X [] i j F) : Reached S X j :=
  .step h (topItem_node hi hr.node.toMatch)

/-- A source text is accepted exactly when the top level matches the rest of it, from any position
    that the top level comes to (sec-component-syntax, notation.grammar.whole-input). -/
theorem Reached.accepted_iff {i : Nat} (h : Reached S X i) (hX : ExtSound External.mayBeEmpty S X)
    (XTs : Option Ext) (D : Full.DeclOracle) :
    Int.syntaxErrorInt S X XTs D = none ↔ RestMatches S X i := by
  rw [Int.syntaxErrorInt_none_iff S X XTs D hX, component_iff]
  exact exists_congr fun Γ => h.iff _

/-- When the top level comes to the end, nothing is left to match (sec-component-syntax). -/
theorem Reached.end_accepted (h : Reached S X S.size) (hX : ExtSound External.mayBeEmpty S X) :
    RestMatches S X S.size := by
  obtain ⟨r, hr, _⟩ := component_match_unique S X hX
  have hstar : ∃ r', Match grammar S X (.star topItem) 0 [] r' := by
    generalize he : Expr.ref goal = e at hr
    cases hr with
    | ref hb hm =>
      cases he
      rw [show grammar.rules[goal]? = some (.star topItem) from component_rule] at hb
      cases hb; exact ⟨_, hm⟩
    | _ => cases he
  obtain ⟨r', hr'⟩ := hstar
  have hend := (h.iff r').mp hr'
  have hsome : ∀ {e i Γ r}, Match grammar S X e i Γ r → ∀ e', e = .star e' → r ≠ none := by
    intro e i Γ r hm
    induction hm with
    | starStep _ _ _ ih => intro e' he; exact ih _ rfl
    | starDone => intro _ _ h; cases h
    | _ => intro _ he; cases he
  match r', hend with
  | none, hend => exact absurd rfl (hsome hend _ rfl)
  | some (j, Γ), hend =>
    have h1 := Match.le hX hend rfl
    have h2 := Match.bound hX hend (Nat.le_refl _) rfl
    have : j = S.size := Nat.le_antisymm h2 h1
    exact ⟨Γ, this ▸ hend⟩

/-- **An accepted construct is not a syntax error** (sec-grammar-notation-syntax-errors,
    notation.grammar.whole-input): where the top level of a component comes to the construct, the
    function `syntaxErrorInt`, whose result the commands report, gives no error if and only if the
    top level matches the rest of the source text after the construct; when the construct is the
    last one, there is none. -/
theorem Reads.accepted {i j : Nat} {F : Forest} (hr : Reads S X [] i j F) (hi : S[i]? = some 123)
    (h : Reached S X i) (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    (D : Full.DeclOracle) :
    (Int.syntaxErrorInt S X XTs D = none ↔ RestMatches S X j) ∧
      (j = S.size → Int.syntaxErrorInt S X XTs D = none) := by
  have hj := h.reads hi hr
  refine ⟨hj.accepted_iff hX XTs D, ?_⟩
  rintro rfl
  exact (hj.accepted_iff hX XTs D).mpr (hj.end_accepted hX)

/-! ## The ordered choices before a tag -/

theorem node_rule : grammar.rules[NT.Node]? = some (.choice (.ref NT.Text) (.choice (.ref NT.Comment)
    (.choice (.ref NT.Element) (.choice (.ref NT.Block) (.choice (.ref NT.SpecialTag)
      (.ref NT.ExpressionTag)))))) := by decide +kernel

theorem special_rule : grammar.rules[NT.SpecialTag]? = some (.choice (.ref NT.HtmlTag)
    (.choice (.ref NT.RenderTag) (.choice (.ref NT.ConstTag) (.choice (.ref NT.DebugTag)
      (.ref NT.DeclarationTag))))) := by decide +kernel

theorem block_rule : grammar.rules[NT.Block]? = some (.choice (.ref NT.IfBlock)
    (.choice (.ref NT.EachBlock) (.choice (.ref NT.AwaitBlock) (.choice (.ref NT.KeyBlock)
      (.ref NT.SnippetBlock))))) := by decide +kernel

/-- At a `{`, `Node` is a block, a special tag or an expression tag, in this order
    (sec-fragments-syntax). -/
theorem node_at_brace {i : Nat} (hi : S[i]? = some 123) (r : Option (Nat × Env × Forest)) :
    MatchT grammar S X (.choice (.ref NT.Block) (.choice (.ref NT.SpecialTag)
        (.ref NT.ExpressionTag))) i Γ r →
      MatchT grammar S X (.ref NT.Node) i Γ (r.map fun p => (p.1, Γ, [.node NT.Node i p.1 p.2.2])) := by
  intro h
  have hv : grammar.hidden NT.Node = false := by decide +kernel
  have := MatchT.ref node_rule (.choiceNext (toT_none (noStart_sound hi 4 _ Γ (by decide +kernel)))
    (.choiceNext (toT_none (noStart_sound hi 4 _ Γ (by decide +kernel)))
      (.choiceNext (toT_none (noStart_sound hi 5 _ Γ (by decide +kernel))) h)))
  simpa [Grammar.node, hv] using this

/-- A block tag begins with `#` after `{` and white space (sec-blocks-syntax). -/
theorem block_fails {i k : Nat} (hi : S[i]? = some 123) (hk : WsRun S (i + 1) k)
    (hh : S[k]? ≠ some 35) : Match grammar S X (.ref NT.Block) i Γ none := by
  have hs : ∀ s, (cps s)[0]? = some 35 → ¬ TextAt S k s := by
    intro s h0 ht
    obtain ⟨hl, h0⟩ := List.getElem?_eq_some_iff.mp h0
    exact hh (by rw [ht.head hl, h0])
  refine Match.ref (r := none) block_rule (.choiceNext ?_ (.choiceNext ?_ (.choiceNext ?_
    (.choiceNext ?_ ?_))))
  · exact tag_fails (s := "#if") (by decide +kernel) hi hk (hs _ (by decide))
  · exact tag_fails (s := "#each") (by decide +kernel) hi hk (hs _ (by decide))
  · exact tag_fails (s := "#await") (by decide +kernel) hi hk (hs _ (by decide))
  · exact tag_fails (s := "#key") (by decide +kernel) hi hk (hs _ (by decide))
  · exact tag_fails (s := "#snippet") (by decide +kernel) hi hk (hs _ (by decide))

/-- The special tags with a name begin with `@` and the name after `{` and white space
    (sec-special-tags-syntax). -/
theorem named_fails {i k : Nat} (hi : S[i]? = some 123) (hk : WsRun S (i + 1) k) :
    (¬ TextAt S k "@html" → Match grammar S X (.ref NT.HtmlTag) i Γ none) ∧
    (¬ TextAt S k "@render" → Match grammar S X (.ref NT.RenderTag) i Γ none) ∧
    (¬ TextAt S k "@const" → Match grammar S X (.ref NT.ConstTag) i Γ none) ∧
    (¬ TextAt S k "@debug" → Match grammar S X (.ref NT.DebugTag) i Γ none) :=
  ⟨tag_fails (by decide +kernel) hi hk, tag_fails (by decide +kernel) hi hk,
    tag_fails (by decide +kernel) hi hk, tag_fails (by decide +kernel) hi hk⟩

/-- A special tag that is not a block tag is read by `Node` (sec-fragments-syntax,
    sec-special-tags-syntax). -/
theorem special_reads {i j k : Nat} {F : Forest} (hi : S[i]? = some 123) (hk : WsRun S (i + 1) k)
    (hh : S[k]? ≠ some 35)
    (h : MatchT grammar S X (.ref NT.SpecialTag) i Γ (some (j, Γ, F))) : Reads S X Γ i j F :=
  reads_of_node hi (node_at_brace hi _ (.choiceNext (toT_none (block_fails hi hk hh)) (.choiceOk h)))

/-- The parse tree of a special tag around the tree of the tag (sec-special-tags-syntax). -/
theorem special_ref {i j : Nat} {F : Forest}
    (h : MatchT grammar S X (.choice (.ref NT.HtmlTag)
      (.choice (.ref NT.RenderTag) (.choice (.ref NT.ConstTag) (.choice (.ref NT.DebugTag)
        (.ref NT.DeclarationTag))))) i Γ (some (j, Γ, F))) :
    MatchT grammar S X (.ref NT.SpecialTag) i Γ (some (j, Γ, [.node NT.SpecialTag i j F])) := by
  have hv : grammar.hidden NT.SpecialTag = false := by decide +kernel
  simpa [Grammar.node, hv] using MatchT.ref special_rule h

/-! ## The tags -/

/-- The form of an HTML tag, `{@html expression}` (sec-html-tag-syntax). -/
def htmlParts : List Part :=
  [.text "{", .ws, .text "@html", .ws1, .ext .expression, .ws, .text "}"]

/-- The form of a render tag, `{@render expression}` (sec-render-tag-syntax). -/
def renderParts : List Part :=
  [.text "{", .ws, .text "@render", .ws1, .ext .expression, .ws, .text "}"]

/-- The form of a const tag, `{@const pattern = initializer}` (sec-const-tag-syntax). -/
def constParts : List Part :=
  [.text "{", .ws, .text "@const", .ws1, .ext .pattern, .ws, .text "=", .ws, .ext .expression, .ws,
   .text "}"]

/-- The form of a debug tag without arguments, `{@debug}` (sec-debug-tag-syntax). -/
def debugEmptyParts : List Part := [.text "{", .ws, .text "@debug", .ws, .text "}"]

/-- The form of a debug tag with arguments, `{@debug a, b}` (sec-debug-tag-syntax). White space
    before the arguments belongs to the match of `@Expression` and is not required. -/
def debugArgsParts : List Part :=
  [.text "{", .ws, .text "@debug", .ext .expression, .ws, .text "}"]

/-- The text from `i` to `j` is a debug tag (sec-debug-tag-syntax): without arguments, or, where
    the text is not that, with arguments. -/
def DebugForm (S : Array Nat) (X : Ext) (Γ : Env) (i j : Nat) (F : Forest) : Prop :=
  Form S X Γ debugEmptyParts i j F ∨
    (¬ ∃ j' F', Form S X Γ debugEmptyParts i j' F') ∧ Form S X Γ debugArgsParts i j F

/-- **The texts that `HtmlTag` matches** (html-tag.syntax). -/
theorem html_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.HtmlTag) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, Form S X Γ htmlParts i j F₀ ∧ F = [.node NT.HtmlTag i j F₀] :=
  production_iff (by decide +kernel) (by decide +kernel) i j F

/-- **The texts that `RenderTag` matches** (render.syntax). -/
theorem render_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.RenderTag) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, Form S X Γ renderParts i j F₀ ∧ F = [.node NT.RenderTag i j F₀] :=
  production_iff (by decide +kernel) (by decide +kernel) i j F

/-- **The texts that `ConstTag` matches** (const.syntax). -/
theorem const_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.ConstTag) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, Form S X Γ constParts i j F₀ ∧ F = [.node NT.ConstTag i j F₀] :=
  production_iff (by decide +kernel) (by decide +kernel) i j F

/-- White space and `}` either match or fail (sec-match). -/
theorem wsBrace_total (i : Nat) (Γ : Env) :
    Match grammar S X (seqOf [.ws, .text "}"]) i Γ none ∨
      ∃ j, Match grammar S X (seqOf [.ws, .text "}"]) i Γ (some (j, Γ)) := by
  obtain ⟨k, hk, _⟩ := star_run (S := S) (X := X) i Γ
  have h2 : Match grammar S X (.ref NT.OptionalWhiteSpace) i Γ (some (k, Γ)) :=
    (optional_iff _ _ _).mpr ⟨k, rfl, hk⟩
  have h3 := Match.lit (g := grammar) (S := S) (X := X) (cps := cps "}") (ci := false) (i := k) (Γ := Γ)
  cases hl : litStep S (cps "}") false k with
  | none => rw [hl] at h3; exact .inl (.seqOk h2 h3)
  | some j => rw [hl] at h3; exact .inr ⟨j, .seqOk h2 h3⟩

/-- **The texts that `DebugTag` matches** (debug.syntax). -/
theorem debug_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.DebugTag) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, DebugForm S X Γ i j F₀ ∧ F = [.node NT.DebugTag i j F₀] := by
  have hrule : grammar.rules[NT.DebugTag]? = some (.seq (Part.text "{").expr (.seq Part.ws.expr
      (.seq (Part.text "@debug").expr (.choice (seqOf [.ws, .text "}"])
        (seqOf [.ext .expression, .ws, .text "}"]))))) := by decide +kernel
  rw [ref_iff hrule (by decide +kernel)]
  constructor
  · rintro ⟨rfl, Γ₁, F₀, h, rfl⟩
    refine ⟨rfl, F₀, ?_, rfl⟩
    obtain ⟨a, _, A, _, h1, k1, rfl⟩ := seq_iff.mp h
    obtain ⟨rfl, h1⟩ := (part_iff _ _ _ _).mp h1
    clear h
    obtain ⟨b, _, B, _, h2, k2, rfl⟩ := seq_iff.mp k1
    obtain ⟨rfl, h2⟩ := (part_iff _ _ _ _).mp h2
    clear k1
    obtain ⟨c, _, C, G, h3, h, rfl⟩ := seq_iff.mp k2
    clear k2
    obtain ⟨rfl, h3⟩ := (part_iff _ _ _ _).mp h3
    generalize hr : some (j, Γ₁, G) = r at h
    cases h with
    | choiceOk h =>
      cases hr
      exact .inl ⟨a, A, _, h1, ⟨b, B, _, h2, ⟨c, C, G, h3, ((seqOf_iff _ _ _ _).mp h).2, rfl⟩, rfl⟩, rfl⟩
    | choiceNext h0 h =>
      cases hr
      refine .inr ⟨?_, a, A, _, h1, ⟨b, B, _, h2, ⟨c, C, G, h3, ((seqOf_iff _ _ _ _).mp h).2, rfl⟩, rfl⟩, rfl⟩
      rintro ⟨j', F', a', A', _, h1', ⟨b', B', _, h2', ⟨c', C', G', h3', h', rfl⟩, rfl⟩, rfl⟩
      obtain ⟨_, rfl, _⟩ := h1
      obtain ⟨_, rfl, _⟩ := h1'
      obtain rfl := h2.1.unique h2'.1
      obtain ⟨_, rfl, _⟩ := h3
      obtain ⟨_, rfl, _⟩ := h3'
      cases h0.det ((seqOf_iff _ _ _ _).mpr ⟨rfl, h'⟩)
  · rintro ⟨rfl, F₀, h, rfl⟩
    refine ⟨rfl, Γ', F₀, ?_, rfl⟩
    rcases h with h | ⟨hn, h⟩
    · obtain ⟨a, A, _, h1, ⟨b, B, _, h2, ⟨c, C, G, h3, h, rfl⟩, rfl⟩, rfl⟩ := h
      exact .seqOk ((part_iff _ _ _ _).mpr ⟨rfl, h1⟩) (.seqOk ((part_iff _ _ _ _).mpr ⟨rfl, h2⟩)
        (.seqOk ((part_iff _ _ _ _).mpr ⟨rfl, h3⟩) (.choiceOk ((seqOf_iff _ _ _ _).mpr ⟨rfl, h⟩))))
    · obtain ⟨a, A, _, h1, ⟨b, B, _, h2, ⟨c, C, G, h3, h, rfl⟩, rfl⟩, rfl⟩ := h
      refine .seqOk ((part_iff _ _ _ _).mpr ⟨rfl, h1⟩) (.seqOk ((part_iff _ _ _ _).mpr ⟨rfl, h2⟩)
        (.seqOk ((part_iff _ _ _ _).mpr ⟨rfl, h3⟩) (.choiceNext ?_ ((seqOf_iff _ _ _ _).mpr ⟨rfl, h⟩))))
      rcases wsBrace_total (S := S) (X := X) c Γ' with h0 | ⟨j', h0⟩
      · exact toT_none h0
      · obtain ⟨F', h0⟩ := toT h0
        exact absurd ⟨j', _, a, A, _, h1, ⟨b, B, _, h2, ⟨c, C, F', h3, ((seqOf_iff _ _ _ _).mp h0).2,
          rfl⟩, rfl⟩, rfl⟩ hn

/-- The first three parts of a tag: `{`, white space and the name (sec-special-tags-syntax). -/
theorem Form.name {s : String} {ps : List Part} {i j : Nat} {F : Forest}
    (h : Form S X Γ (.text "{" :: .ws :: .text s :: ps) i j F) :
    S[i]? = some 123 ∧ ∃ k, WsRun S (i + 1) k ∧ TextAt S k s := by
  obtain ⟨a, _, _, ⟨h1, rfl, _⟩, ⟨b, _, _, ⟨h2, _⟩, ⟨_, _, _, ⟨h3, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨h1.head (by decide), b, h2, h3⟩

/-- A tag name begins with `@`, not with `#` (sec-special-tags-syntax). -/
theorem TextAt.not_hash {k : Nat} {s : String} (h : TextAt S k s) (h0 : (cps s)[0]? = some 64) :
    S[k]? ≠ some 35 := by
  obtain ⟨hl, h0⟩ := List.getElem?_eq_some_iff.mp h0
  rw [h.head hl, h0]; decide

/-- **Every HTML tag is accepted** (html-tag.syntax): where a text has the form of `HtmlTag`,
    whatever its expression, the component is read through it (`Reads`), as an HTML tag. With
    `html_iff`, these are all the texts that `HtmlTag` matches. -/
theorem html_accepted {i j : Nat} {F : Forest} (h : Form S X Γ htmlParts i j F) :
    Reads S X Γ i j [.node NT.SpecialTag i j [.node NT.HtmlTag i j F]] := by
  obtain ⟨hi, k, hk, ht⟩ := h.name
  exact special_reads hi hk (ht.not_hash (by decide))
    (special_ref (.choiceOk ((html_iff _ _ _).mpr ⟨rfl, F, h, rfl⟩)))

/-- **Every render tag is accepted** (render.syntax): as `html_accepted`, for `RenderTag`. -/
theorem render_accepted {i j : Nat} {F : Forest} (h : Form S X Γ renderParts i j F) :
    Reads S X Γ i j [.node NT.SpecialTag i j [.node NT.RenderTag i j F]] := by
  obtain ⟨hi, k, hk, ht⟩ := h.name
  have hf := named_fails (X := X) (Γ := Γ) hi hk
  exact special_reads hi hk (ht.not_hash (by decide)) (special_ref
    (.choiceNext (toT_none (hf.1 fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
      (.choiceOk ((render_iff _ _ _).mpr ⟨rfl, F, h, rfl⟩))))

/-- **Every const tag is accepted** (const.syntax): as `html_accepted`, for `ConstTag`, whatever
    pattern and initializer the external nonterminals match. -/
theorem const_accepted {i j : Nat} {F : Forest} (h : Form S X Γ constParts i j F) :
    Reads S X Γ i j [.node NT.SpecialTag i j [.node NT.ConstTag i j F]] := by
  obtain ⟨hi, k, hk, ht⟩ := h.name
  have hf := named_fails (X := X) (Γ := Γ) hi hk
  exact special_reads hi hk (ht.not_hash (by decide)) (special_ref
    (.choiceNext (toT_none (hf.1 fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
      (.choiceNext (toT_none (hf.2.1 fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
        (.choiceOk ((const_iff _ _ _).mpr ⟨rfl, F, h, rfl⟩)))))

/-- **Every debug tag is accepted** (debug.syntax): as `html_accepted`, for `DebugTag`, without
    arguments and with any arguments. -/
theorem debug_accepted {i j : Nat} {F : Forest} (h : DebugForm S X Γ i j F) :
    Reads S X Γ i j [.node NT.SpecialTag i j [.node NT.DebugTag i j F]] := by
  obtain ⟨hi, k, hk, ht⟩ : S[i]? = some 123 ∧ ∃ k, WsRun S (i + 1) k ∧ TextAt S k "@debug" := by
    rcases h with h | ⟨_, h⟩ <;> exact h.name
  have hf := named_fails (X := X) (Γ := Γ) hi hk
  exact special_reads hi hk (ht.not_hash (by decide)) (special_ref
    (.choiceNext (toT_none (hf.1 fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
      (.choiceNext (toT_none (hf.2.1 fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
        (.choiceNext (toT_none (hf.2.2.1 fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
          (.choiceOk ((debug_iff _ _ _).mpr ⟨rfl, F, h, rfl⟩))))))

/-! ## The snippet block -/

/-- The form of a snippet block (sec-snippet-block-syntax): the opening tag with the name and the
    parameter list, white space allowed before and after the list, the body, and the closing
    tag. -/
def snippetParts : List Part :=
  [.text "{", .ws, .text "#snippet", .ws1, .nt NT.Identifier, .ws, .ext .snippetParameters, .ws,
   .text "}", .nt NT.Fragment, .nt NT.SnippetBlockClose]

/-- The form of the closing tag, `{/snippet}` (sec-snippet-block-syntax). -/
def snippetCloseParts : List Part := [.text "{", .ws, .text "/snippet", .ws, .text "}"]

/-- **The texts that `SnippetBlock` matches** (snippet.syntax). -/
theorem snippet_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.SnippetBlock) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, Form S X Γ snippetParts i j F₀ ∧ F = [.node NT.SnippetBlock i j F₀] :=
  production_iff (by decide +kernel) (by decide +kernel) i j F

/-- **The texts that `SnippetBlockClose` matches** (snippet.syntax). -/
theorem snippetClose_iff (i j : Nat) (F : Forest) :
    MatchT grammar S X (.ref NT.SnippetBlockClose) i Γ (some (j, Γ', F)) ↔
      Γ' = Γ ∧ ∃ F₀, Form S X Γ snippetCloseParts i j F₀ ∧ F = [.node NT.SnippetBlockClose i j F₀] :=
  production_iff (by decide +kernel) (by decide +kernel) i j F

/-- `Block` reads a snippet block: no other block begins with `#snippet` (sec-blocks-syntax). -/
theorem snippet_block {i k : Nat} (hi : S[i]? = some 123) (hk : WsRun S (i + 1) k)
    (ht : TextAt S k "#snippet") {r : Option (Nat × Env × Forest)}
    (h : MatchT grammar S X (.ref NT.SnippetBlock) i Γ r) :
    MatchT grammar S X (.ref NT.Block) i Γ (r.map fun p => (p.1, Γ, [.node NT.Block i p.1 p.2.2])) := by
  have hv : grammar.hidden NT.Block = false := by decide +kernel
  have := MatchT.ref block_rule
    (.choiceNext (toT_none (tag_fails (X := X) (Γ := Γ) (s := "#if") (by decide +kernel) hi hk
        fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
      (.choiceNext (toT_none (tag_fails (s := "#each") (by decide +kernel) hi hk
          fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
        (.choiceNext (toT_none (tag_fails (s := "#await") (by decide +kernel) hi hk
            fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide)))
          (.choiceNext (toT_none (tag_fails (s := "#key") (by decide +kernel) hi hk
              fun h' => absurd (ht.agree h' 1 (by decide) (by decide)) (by decide))) h))))
  simpa [Grammar.node, hv] using this

/-- **Every snippet block is accepted** (snippet.syntax): where a text has the form of
    `SnippetBlock`, whatever parameter list `@SnippetParameters` matches (default values,
    destructuring patterns, a trailing comma: sec-externalsnippetparameters), with any white space
    before and after it, the component is read through it, as a snippet block. -/
theorem snippet_accepted {i j : Nat} {F : Forest} (h : Form S X Γ snippetParts i j F) :
    Reads S X Γ i j [.node NT.Block i j [.node NT.SnippetBlock i j F]] := by
  obtain ⟨hi, k, hk, ht⟩ := h.name
  exact reads_of_node hi (node_at_brace hi _ (.choiceOk
    (snippet_block hi hk ht ((snippet_iff _ _ _).mpr ⟨rfl, F, h, rfl⟩))))

end

end SvelteSyntax.Pkg10TemplateTags01
