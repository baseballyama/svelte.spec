/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: a text that starts an if, each, key or
  await block (`Starts`), and that `Node` is that block there, or fails (sec-blocks-syntax,
  sec-fragments-syntax).
-/
import SvelteSyntax.Pkg09ControlFlow03Text
import SvelteSyntax.Pkg09ControlFlow01Classify

namespace SvelteSyntax.Pkg09ControlFlow03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (Answers Level Enter Opener syntaxErrorBlk syntaxErrorBlk_none_iff J
  tags_no enter_other content_ends opener_end omitted_no Around RootDead LevelDead r6 r16 r17 r65)
open SvelteSyntax.Pkg10TemplateTags01 (Part TextAt cps toT tag_fails opensWith Reads Reached RestMatches topItem reads_of_node
  node_at_brace block_rule node_rule noStart_sound topItem_node component_rule Reached.accepted_iff toT_none)

variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {t j j₀ : Nat} {L : Level}

/-! ## A text that starts a block -/

/-- The four blocks of chapter 9 (sec-blocks-syntax). -/
inductive BlockName where
  | if_ | each | key | await
deriving DecidableEq, Repr

/-- The word of the opening tag (sec-blocks-syntax). -/
def BlockName.word : BlockName → String
  | .if_ => "#if" | .each => "#each" | .key => "#key" | .await => "#await"

/-- The production of the block. -/
def BlockName.nt : BlockName → Nat
  | .if_ => NT.IfBlock | .each => NT.EachBlock | .key => NT.KeyBlock | .await => NT.AwaitBlock

/-- **The text at `t` starts the block** (if.syntax, each.syntax, key.syntax, await.syntax): `{`,
    optional white space, and `#` immediately followed by the name of the block. -/
structure Starts (S : Array Nat) (n : BlockName) (t : Nat) : Prop where
  brace : S[t]? = some 123
  word : ∃ u, WsRun S (t + 1) u ∧ TextAt S u n.word

/-- The texts that are the block (if.syntax, each.syntax, key.syntax, await.syntax). -/
def BlockName.Text (S : Array Nat) (X : Ext) (Γ : Env) : BlockName → Nat → Nat → Prop
  | .if_ => IfText S X Γ | .each => EachText S X Γ | .key => KeyText S X Γ | .await => AwaitText S X Γ

/-- The production matches exactly the texts of the block. -/
theorem nt_iff (hA : Answers S X) (n : BlockName) :
    Match grammar S X (.ref n.nt) t Γ (some (j, Γ')) ↔ Γ' = Γ ∧ n.Text S X Γ t j := by
  cases n with
  | if_ => exact if_iff hA t j
  | each => exact each_iff hA t j
  | key => exact key_iff t j
  | await => exact await_iff t j

/-- A block starts with the text that starts it. -/
theorem starts_of_text (n : BlockName) (h : n.Text S X Γ t j) : Starts S n t := by
  have key : ∀ {s ps m}, Parts S X Γ (.text "{" :: .ws :: .text s :: ps) t m →
      S[t]? = some 123 ∧ ∃ u, WsRun S (t + 1) u ∧ TextAt S u s := by
    intro s ps m h
    obtain ⟨h1, u, h2, h3, -⟩ := h.open
    exact ⟨h1, u, h2, h3⟩
  cases n with
  | if_ => obtain ⟨m, h, -⟩ := h; exact ⟨(key h).1, (key h).2⟩
  | each => obtain ⟨a, _, _, _, _, _, h, -⟩ := h; exact ⟨(key h).1, (key h).2⟩
  | key => obtain ⟨m, h, -⟩ := h; exact ⟨(key h).1, (key h).2⟩
  | await => obtain ⟨m, h, -⟩ := h; exact ⟨(key h).1, (key h).2⟩

theorem Starts.hash {n : BlockName} (h : Starts S n t) : ∃ u, WsRun S (t + 1) u ∧ S[u]? = some 35 := by
  obtain ⟨u, h1, h2⟩ := h.word
  exact ⟨u, h1, text1 (by cases n <;> decide) h2⟩

/-- At a text that starts a block, no other block production matches (sec-blocks-syntax). -/
theorem Starts.others {n : BlockName} (h : Starts S n t) {k : Nat} {s : String} (ho : opensWith k s = true)
    (hd : differ n.word s = true) : Match grammar S X (.ref k) t Γ none := by
  obtain ⟨u, h1, h2⟩ := h.word
  exact tag_fails ho h.brace h1 (differ_text hd h2)

/-- **At a text that starts a block, `Block` is that block** (sec-blocks-syntax), whether its
    production matches or fails. -/
theorem Starts.block {n : BlockName} (h : Starts S n t) {r : Option (Nat × Env × Forest)}
    (hm : MatchT grammar S X (.ref n.nt) t Γ r) :
    MatchT grammar S X (.ref NT.Block) t Γ (r.map fun p => (p.1, Γ, [.node NT.Block t p.1 p.2.2])) := by
  have hv : grammar.hidden NT.Block = false := by decide +kernel
  have o1 : n ≠ .if_ → MatchT grammar S X (.ref NT.IfBlock) t Γ none := fun hn =>
    toT_none (h.others (s := "#if") (by decide +kernel) (by cases n <;> first | decide | exact absurd rfl hn))
  have o2 : n ≠ .each → MatchT grammar S X (.ref NT.EachBlock) t Γ none := fun hn =>
    toT_none (h.others (s := "#each") (by decide +kernel) (by cases n <;> first | decide | exact absurd rfl hn))
  have o3 : n ≠ .await → MatchT grammar S X (.ref NT.AwaitBlock) t Γ none := fun hn =>
    toT_none (h.others (s := "#await") (by decide +kernel) (by cases n <;> first | decide | exact absurd rfl hn))
  have o4 : n ≠ .key → MatchT grammar S X (.ref NT.KeyBlock) t Γ none := fun hn =>
    toT_none (h.others (s := "#key") (by decide +kernel) (by cases n <;> first | decide | exact absurd rfl hn))
  have o5 : MatchT grammar S X (.ref NT.SnippetBlock) t Γ none :=
    toT_none (h.others (s := "#snippet") (by decide +kernel) (by cases n <;> decide))
  have choose : ∀ {a b : Expr} {r}, MatchT grammar S X a t Γ r → (r = none → MatchT grammar S X b t Γ none) →
      MatchT grammar S X (.choice a b) t Γ r := by
    intro a b r h1 h2
    cases r with
    | none => exact .choiceNext h1 (h2 rfl)
    | some p => exact .choiceOk h1
  suffices hb : MatchT grammar S X (.choice (.ref NT.IfBlock) (.choice (.ref NT.EachBlock) (.choice (.ref NT.AwaitBlock)
      (.choice (.ref NT.KeyBlock) (.ref NT.SnippetBlock))))) t Γ r by
    simpa [Grammar.node, hv] using MatchT.ref block_rule hb
  cases n with
  | if_ => exact choose hm fun _ => .choiceNext (o2 (by simp)) (.choiceNext (o3 (by simp)) (.choiceNext (o4 (by simp)) o5))
  | each => exact .choiceNext (o1 (by simp)) (choose hm fun _ => .choiceNext (o3 (by simp)) (.choiceNext (o4 (by simp)) o5))
  | await => exact .choiceNext (o1 (by simp)) (.choiceNext (o2 (by simp)) (choose hm fun _ => .choiceNext (o4 (by simp)) o5))
  | key => exact .choiceNext (o1 (by simp)) (.choiceNext (o2 (by simp)) (.choiceNext (o3 (by simp)) (choose hm fun _ => o5)))

/-- At a text that starts a block, no tag matches: `#` begins neither a special tag nor an expression
    tag (sec-special-tags-syntax, sec-expression-tags-syntax). -/
theorem Starts.tags {n : BlockName} (h : Starts S n t) (hA : Answers S X) :
    Match grammar S X (.choice (.ref NT.SpecialTag) (.ref NT.ExpressionTag)) t Γ none := by
  obtain ⟨u, h1, h2⟩ := h.hash
  exact (tags_no (P := anyFail) (T := anyFail) (D := noDecl) (stk := []) (h := false) hA h.brace h1 (.inl h2)
    (fun _ _ _ _ _ => trivial) (by simp)).run

/-- **At a text that starts a block, `Node` is that block or fails** (sec-fragments-syntax,
    sec-blocks-syntax): with the parse tree. -/
theorem Starts.node {n : BlockName} (h : Starts S n t) (hA : Answers S X) (r : Option (Nat × Env × Forest))
    (hm : MatchT grammar S X (.ref n.nt) t Γ r) :
    MatchT grammar S X (.ref NT.Node) t Γ (r.map fun p => (p.1, Γ, [.node NT.Node t p.1 [.node NT.Block t p.1 p.2.2]])) := by
  cases r with
  | some p => simpa using node_at_brace h.brace _ (.choiceOk (h.block hm))
  | none => simpa using node_at_brace h.brace _ (.choiceNext (h.block hm) (toT_none (h.tags hA)))

end SvelteSyntax.Pkg09ControlFlow03
