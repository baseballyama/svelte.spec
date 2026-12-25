/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: if.syntax, each.syntax, key.syntax
  and await.syntax.

  "An implementation MUST accept every if block matched by `IfBlock`, and MUST reject every other
  text that starts an if block." A text starts a block at `t` when `{`, optional white space and
  the opening word (`#if`, `#each`, `#key`, `#await`) stand there (`Starts`). At every place `t`
  where a fragment is being read (`Inside`), in any construct:

  - if the text from `t` to some `j` is the block (`IfText`, `EachText`, `KeyText`, `AwaitText`), it is
    accepted: it is read as one node, that block, the reading goes on at `j`, and the source text is
    accepted exactly when the text from `j` on completes the constructs that are open there (`Accepts`);
  - otherwise the source text is rejected, whatever stands before and after it: the function
    `syntaxErrorBlk`, which the command `ast-blocks` runs, gives a syntax error.

  The early errors of the blocks are other requirements.
-/
import SvelteSyntax.Pkg09ControlFlow03Needs

namespace SvelteSyntax.Pkg09ControlFlow03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (Answers Level Enter Opener syntaxErrorBlk syntaxErrorBlk_none_iff J
  tags_no enter_other content_ends opener_end omitted_no Around RootDead LevelDead r6 r16 r17 r65)
open SvelteSyntax.Pkg10TemplateTags01 (Part TextAt cps toT tag_fails opensWith Reads Reached RestMatches topItem reads_of_node
  node_at_brace block_rule node_rule noStart_sound topItem_node component_rule Reached.accepted_iff toT_none)

variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {t j j₀ : Nat} {L : Level}

/-! ## The place where the block stands -/

/-- Where a block stands, an item of the content is a node (sec-fragments-syntax,
    sec-implicitly-closed-elements, sec-component-syntax). -/
theorem item_node (hb : S[t]? = some 123) (h : Match grammar S X (.ref NT.Node) t Γ (some (j, Γ))) :
    Match grammar S X L.iter t Γ (some (j, Γ)) := by
  have he : Enter S X L Γ t := enter_other (by rw [hb]; simp) L
  have h9 : Match grammar S X (.ref NT.ScriptElement) t Γ none := noStart_sound hb 4 _ _ (by decide +kernel)
  have h13 : Match grammar S X (.ref NT.StyleElement) t Γ none := noStart_sound hb 4 _ _ (by decide +kernel)
  have h44 : Match grammar S X (.ref NT.RegularElementOmittedEnd) t Γ none := noStart_sound hb 4 _ _ (by decide +kernel)
  cases L with
  | root => exact .choiceNext h9 (.choiceNext h13 (.seqOk (Match.not (r := none) he) h))
  | fam n => exact .seqOk (Match.not (r := none) he) (.seqOk (.starDone h44) h)
  | _ => exact h

/-- At the component root, the top level of the component comes to the place. -/
theorem Inside.reached {b : Nat} (h : Inside S X L Γ j₀ b j) (hL : L = .root) : Γ = [] ∧ b = j ∧ Reached S X b := by
  induction h with
  | root => exact ⟨rfl, rfl, .start⟩
  | item _ hm ih =>
    subst hL
    obtain ⟨rfl, -, h⟩ := ih rfl
    exact ⟨rfl, rfl, .step h (by rw [show topItem = Level.root.iter by decide +kernel]; exact hm)⟩
  | omitted => cases hL
  | block _ _ h _ => subst hL; cases h
  | clause _ h _ => subst hL; cases h
  | element _ _ _ _ h => subst hL; cases h
  | options => cases hL

/-- **A node that cannot be read rejects the source text** (sec-fragments-syntax,
    notation.grammar.whole-input): where a fragment is being read, in any construct, at `{`, white space
    and `#`. -/
theorem rejected_of_node (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) {u : Nat} (hb : S[t]? = some 123)
    (hw : WsRun S (t + 1) u) (hu : S[u]? = some 35) (hn : Match grammar S X (.ref NT.Node) t Γ none)
    (XTs : Option Ext) (D : DeclOracle) : syntaxErrorBlk S X XTs D ≠ none := by
  have hu' := (Array.getElem?_eq_some_iff.mp hu).1
  have h1 := hw.1
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have hop : Opener S t (S.size + 1) := .inl ⟨hb, u, hw, by omega, hu⟩
  have hnode : ∀ s, J S X anyFail anyFail s (.ref 16) t Γ none true := by
    intro s
    have hm := Pkg09ControlFlow01.ref_none r16 hn
    cases hm with
    | choiceNext _ hm =>
      refine .refN r16 ((J.choiceR (h₁ := true) (h₂ := false) (.refN r17 (.plus (.seqNo (.clsNo ?_ trivial
        fun _ => trivial)))) (ofRun hm)).flag (by simp))
      unfold clsStep; rw [hb]; rfl
  have hL : Pkg09ControlFlow01.Low S X noDecl (S.size + 1) anyFail := low
  have hd : LevelDead S X anyFail anyFail (S.size + 1) L Γ j₀ t := by
    intro s₁ s₂ s₃ h1 _ _
    exact ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s _ _ => hnode s) h1,
      opener_end hL hop (enter_other hne L) s₂ s₃, rfl⟩
  obtain ⟨e, he, hr⟩ := (dead_of_inside hA hL hx).2.2.2 (by omega) hd
  intro hnone
  obtain ⟨Γ₁, hm⟩ := (syntaxErrorBlk_none_iff S X XTs D hA.sound).mp hnone
  have := hm.det hr.run
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact he this.1.symm

/-! ## The requirements -/

/-- **A block is accepted where it stands**: at the place `t` in the content of the construct `L`, it is
    read as one node, the block (`n.nt`), up to `j`; every content, and the top level of the
    component, has at `t` the results that it has at `j` (`Reads`); and at `j` the same content is being
    read. The source text is accepted exactly when what stands after the block completes the open constructs
    (`whole`: `RestOf` speaks only of the text from `j` on), so nothing about the block rejects it; at the
    top level this is that the rest after the block matches (`rest`). Every place has such an `E`
    (`Inside.within`). -/
structure Accepts (S : Array Nat) (X : Ext) (n : BlockName) (L : Level) (Γ : Env) (j₀ t j : Nat) : Prop where
  reads : ∃ F, Reads S X Γ t j [.node NT.Block t j [.node n.nt t j F]]
  goes : Inside S X L Γ j₀ j j
  whole : ∀ E, Within S X L Γ j₀ t t E → ∀ XTs D, syntaxErrorBlk S X XTs D = none ↔ RestOf S X L Γ E j
  rest : L = .root → ∀ XTs D, syntaxErrorBlk S X XTs D = none ↔ RestMatches S X j

theorem accepts (hA : Answers S X) (n : BlockName) (hx : Inside S X L Γ j₀ t t) (h : n.Text S X Γ t j) :
    Accepts S X n L Γ j₀ t j := by
  have hs := starts_of_text n h
  obtain ⟨F, hF⟩ := toT ((nt_iff (Γ' := Γ) hA n).mpr ⟨rfl, h⟩)
  have hv : grammar.hidden n.nt = false := by cases n <;> decide +kernel
  obtain ⟨F₀, rfl⟩ : ∃ F₀, F = [.node n.nt t j F₀] := by
    obtain ⟨b, hb⟩ : ∃ b, grammar.rules[n.nt]? = some b := by cases n <;> exact ⟨_, Array.getElem?_eq_getElem (by decide +kernel)⟩
    obtain ⟨-, _, F₀, -, h⟩ := (Pkg10TemplateTags01.ref_iff hb hv).mp hF
    exact ⟨F₀, h⟩
  have hm := hs.node hA _ hF
  have hj := Inside.item hx (item_node hs.brace hm.toMatch)
  refine ⟨⟨F₀, reads_of_node hs.brace hm⟩, hj, fun E hw XTs D => ?_, fun hL XTs D => ?_⟩
  · exact accepted_iff hA (hw.item (item_node hs.brace hm.toMatch)) XTs D
  obtain ⟨-, -, hr⟩ := hj.reached hL
  rw [syntaxErrorBlk_none_iff S X XTs D hA.sound, ← Int.syntaxErrorInt_none_iff S X XTs D hA.sound]
  exact hr.accepted_iff hA.sound XTs D

theorem rejects (hA : Answers S X) (n : BlockName) (hx : Inside S X L Γ j₀ t t) (hs : Starts S n t)
    (h : ∀ j, ¬ n.Text S X Γ t j) (XTs : Option Ext) (D : DeclOracle) : syntaxErrorBlk S X XTs D ≠ none := by
  obtain ⟨u, h1, h2⟩ := hs.hash
  have hsz := (Array.getElem?_eq_some_iff.mp hs.brace).1
  have hn : Match grammar S X (.ref n.nt) t Γ none :=
    none_of hA (by cases n <;> decide +kernel) (Nat.le_of_lt hsz) fun j hj => h j ((nt_iff hA n).mp hj).2
  exact rejected_of_node hA hx hs.brace h1 h2 (hs.node hA none (toT_none hn)).toMatch XTs D

/-- **if.syntax.** Where a fragment is being read, in any construct: every text of the form `IfText` is
    accepted as an if block, and any other text that starts with `{`, optional white space and
    `#if` makes the source text rejected, whatever stands around it. -/
theorem if_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) :
    (∀ j, IfText S X Γ t j → Accepts S X .if_ L Γ j₀ t j) ∧
      (Starts S .if_ t → (∀ j, ¬ IfText S X Γ t j) → ∀ XTs D, syntaxErrorBlk S X XTs D ≠ none) :=
  ⟨fun _ h => accepts hA .if_ hx h, fun hs h => rejects hA .if_ hx hs h⟩

/-- **each.syntax.** As `if_syntax`, for `EachText` and `#each`. -/
theorem each_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) :
    (∀ j, EachText S X Γ t j → Accepts S X .each L Γ j₀ t j) ∧
      (Starts S .each t → (∀ j, ¬ EachText S X Γ t j) → ∀ XTs D, syntaxErrorBlk S X XTs D ≠ none) :=
  ⟨fun _ h => accepts hA .each hx h, fun hs h => rejects hA .each hx hs h⟩

/-- **key.syntax.** As `if_syntax`, for `KeyText` and `#key`. -/
theorem key_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) :
    (∀ j, KeyText S X Γ t j → Accepts S X .key L Γ j₀ t j) ∧
      (Starts S .key t → (∀ j, ¬ KeyText S X Γ t j) → ∀ XTs D, syntaxErrorBlk S X XTs D ≠ none) :=
  ⟨fun _ h => accepts hA .key hx h, fun hs h => rejects hA .key hx hs h⟩

/-- **await.syntax.** As `if_syntax`, for `AwaitText` and `#await`. -/
theorem await_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ t t) :
    (∀ j, AwaitText S X Γ t j → Accepts S X .await L Γ j₀ t j) ∧
      (Starts S .await t → (∀ j, ¬ AwaitText S X Γ t j) → ∀ XTs D, syntaxErrorBlk S X XTs D ≠ none) :=
  ⟨fun _ h => accepts hA .await hx h, fun hs h => rejects hA .await hx hs h⟩

/-- **In an accepted source text, every text that starts a block is that block** (if.syntax, each.syntax,
    key.syntax, await.syntax): there is a `j` up to which it has the form of the block, no other
    text from `t` is, and the reading goes on there. -/
theorem accepted_blocks (hA : Answers S X) (n : BlockName) (hx : Inside S X L Γ j₀ t t) (hs : Starts S n t)
    {XTs : Option Ext} {D : DeclOracle} (h : syntaxErrorBlk S X XTs D = none) :
    ∃ j, n.Text S X Γ t j ∧ (∀ j', n.Text S X Γ t j' → j' = j) ∧ Accepts S X n L Γ j₀ t j := by
  apply Classical.byContradiction
  intro hn
  refine rejects hA n hx hs (fun j hj => hn ⟨j, hj, fun j' hj' => ?_, accepts hA n hx hj⟩) XTs D h
  have := ((nt_iff (Γ' := Γ) hA n).mpr ⟨rfl, hj'⟩).det ((nt_iff (Γ' := Γ) hA n).mpr ⟨rfl, hj⟩)
  simpa using this

/-- Whether an expression refers to one of the nonterminals `ns`. -/
def refersTo (ns : List Nat) : Expr → Bool
  | .ref n => ns.contains n
  | .capture _ e | .star e | .plus e | .opt e | .and e | .not e => refersTo ns e
  | .seq a b | .choice a b => refersTo ns a || refersTo ns b
  | _ => false

/-- The nonterminals whose productions refer to one of `ns`. -/
def usersOf (ns : List Nat) : List Nat :=
  (List.range grammar.rules.size).filter fun n => (grammar.rules[n]?.map (refersTo ns)).getD false

/-- **Where blocks stand in the grammar** (sec-fragments-syntax): `Block` is only an alternative of
    `Node`; a `Node` is read only in the component root, in `Fragment` and in the contents of the elements
    whose end tag may be omitted; and those are read only in the productions listed, each of
    which has its constructors in `Inside` (`<svelte:options>`, a regular element, a regular element with an
    omitted end tag, the clauses of the blocks, a component, a special element). -/
theorem block_places :
    usersOf [NT.Block] = [NT.Node] ∧
    usersOf [NT.Node] = [NT.Component, NT.Fragment, NT.RegularElementLiContent, NT.RegularElementDtContent,
      NT.RegularElementPContent, NT.RegularElementRtContent, NT.RegularElementOptgroupContent,
      NT.RegularElementOptionContent, NT.RegularElementTbodyContent, NT.RegularElementTfootContent,
      NT.RegularElementTrContent, NT.RegularElementTdContent] ∧
    usersOf (NT.Component :: Pkg10TemplateTags01.contents) = [NT.SvelteOptionsElement, NT.RegularElement,
      NT.RegularElementOmittedEnd, NT.IfBlock, NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlock, NT.EachBlockElse,
      NT.KeyBlock, NT.AwaitBlockRest, NT.AwaitBlockThen, NT.AwaitBlockCatch, NT.SnippetBlock, NT.ComponentElement,
      NT.SpecialElementTag] := by
  decide +kernel

/-- The function `syntaxErrorInt` of the other commands gives an error for the same source texts
    (sec-grammar-notation-syntax-errors). -/
theorem same_as_int (hA : Answers S X) (XTs : Option Ext) (D : DeclOracle) :
    syntaxErrorBlk S X XTs D = none ↔ Int.syntaxErrorInt S X XTs D = none := by
  rw [syntaxErrorBlk_none_iff S X XTs D hA.sound, Int.syntaxErrorInt_none_iff S X XTs D hA.sound]

end SvelteSyntax.Pkg09ControlFlow03
