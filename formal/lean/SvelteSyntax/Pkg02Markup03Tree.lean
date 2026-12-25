/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: the parse tree of a component. Every node of it
  is a match of its production (`Matched`), and the fragments of a block end in front of `{`
  (`block_follow`), so that no element inside a block ends at an end tag or start tag outside it
  (sec-implicitly-closed-elements).
-/
import SvelteSyntax.Pkg02Markup03Element

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_any inv_ref inv_capture inv_seq inv_choice
  inv_plus inv_and inv_not inv_seq_some lit_some lit1_some ref_some ws_some avoids MatchT.avoids Tree)

variable {S : Array Nat} {X : Ext}

/-- The range `[i, j)` with the children `cs` is a match of the production of the nonterminal `n`
    (sec-match step 3). -/
def Matched (S : Array Nat) (X : Ext) (n i j : Nat) (cs : Forest) : Prop :=
  ∃ b Γ Γ', grammar.rules[n]? = some b ∧ MatchT grammar S X b i Γ (some (j, Γ', cs))

theorem matched_tree {e i Γ j Γ' ts} (h : MatchT grammar S X e i Γ (some (j, Γ', ts))) :
    ∀ t ∈ ts, Tree (Matched S X) t :=
  Pkg02Markup02.MatchT.tree (fun _ _ _ _ _ _ _ hb _ hm => ⟨_, _, _, hb, hm⟩) h _ _ _ rfl

/-! ## The ends of the fragments of blocks -/

/-- The nonterminals of the clauses of blocks that end where their last fragment does
    (sec-if-block-syntax, sec-each-block-syntax, sec-await-block-syntax). -/
def tails : List Nat := [NT.IfBlockAlternate, NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse,
  NT.AwaitBlockThen, NT.AwaitBlockCatch]

/-- The nonterminals of blocks and their clauses with a fragment (sec-blocks-syntax). -/
def blockRules : List Nat := [NT.IfBlock, NT.EachBlock, NT.KeyBlock, NT.AwaitBlockRest, NT.SnippetBlock] ++ tails

/-- A condition for the text to be `{` where a match of `e` begins, given `T`, that it is where the match
    ends. -/
def leadWith (H : Nat → Bool) : Expr → Bool → Bool
  | .lit cs ci, _ => !ci && cs.head? == some 123
  | .seq a b, T => leadWith H a (leadWith H b T)
  | .choice a b, T => leadWith H a T && leadWith H b T
  | .opt e, T => T && leadWith H e T
  | .ref n, _ => H n
  | _, _ => false

/-- `leadWith` with nonterminals inside each other up to the depth `k`. -/
def leadIn (g : Grammar) : Nat → Expr → Bool → Bool
  | 0 => leadWith fun _ => false
  | k + 1 => leadWith fun n => match g.rules[n]? with
    | some b => leadIn g k b false
    | none => false

/-- `leadIn` for the grammar of the specification. -/
def lead : Nat → Expr → Bool → Bool := leadIn grammar

theorem leadIn_ref {g : Grammar} {k n : Nat} {T : Bool} {b : Expr} (hb : g.rules[n]? = some b)
    (h : leadIn g k (.ref n) T = true) : ∃ k', leadIn g k' b false = true := by
  cases k with
  | zero => simp [leadIn, leadWith] at h
  | succ k => simp only [leadIn, leadWith, hb] at h; exact ⟨k, h⟩

/-- A condition for every fragment and every clause among the nodes of a match of `e` to end in front of
    `{`, given `T`, that the match does. -/
def ends : Expr → Bool → Bool
  | .ref n, T => if n == NT.Fragment || tails.contains n then T else !grammar.hidden n || n == 0 || n == 1
  | .seq a b, T => ends a (lead 3 b T) && ends b T
  | .choice a b, T => ends a T && ends b T
  | .opt e, T => ends e T
  | .lit .., _ | .cls .., _ | .any, _ | .ext _, _ | .and _, _ | .not _, _ => true
  | _, _ => false

theorem lead_sound {e i Γ r} (h : MatchT grammar S X e i Γ r) : ∀ {k T j Γ' ts}, r = some (j, Γ', ts) →
    (T = true → S[j]? = some 123) → lead k e T = true → S[i]? = some 123 := by
  have eqn : ∀ k, ∃ H, lead k = leadWith H := by intro k; cases k <;> exact ⟨_, rfl⟩
  induction h with
  | @lit cs ci i Γ =>
    intro k T j Γ' ts hr _ hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp only [leadWith, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hl
    obtain ⟨rfl, hl⟩ := hl
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨x, hx, -⟩ := hr
    unfold litStep at hx
    split at hx
    · rename_i hh
      cases cs with
      | nil => cases hl
      | cons c cs => cases hl; exact (Pkg09ControlFlow01.litAt_cons.mp hh).1
    · cases hx
  | seqOk _ _ ih₁ ih₂ =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨p1, p2, p3⟩, rfl, h⟩ := hr
    cases h
    exact ih₁ (k := k) rfl (fun h => ih₂ (k := k) rfl hT (by rw [hH]; exact h)) (by rw [hH]; exact hl)
  | seqFail => intro k T j Γ' ts hr; cases hr
  | choiceOk _ ih =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp only [leadWith, Bool.and_eq_true] at hl
    exact ih hr hT (by rw [hH]; exact hl.1)
  | choiceNext _ _ _ ih =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp only [leadWith, Bool.and_eq_true] at hl
    exact ih hr hT (by rw [hH]; exact hl.2)
  | optOk _ ih =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp only [leadWith, Bool.and_eq_true] at hl
    exact ih hr hT (by rw [hH]; exact hl.2)
  | optNone =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp only [leadWith, Bool.and_eq_true] at hl
    cases hr; exact hT hl.1
  | @ref n b i Γ r hb _ ih =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨k', hl⟩ := leadIn_ref hb hl
    cases r with
    | none => cases hr
    | some p => exact ih (k := k') (T := false) rfl (by simp) hl
  | _ =>
    intro k T j Γ' ts hr hT hl
    obtain ⟨H, hH⟩ := eqn k
    rw [hH] at hl
    simp [leadWith] at hl

theorem hidden_nil {n i Γ j Γ' ts} (hn : n = 0 ∨ n = 1) (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) :
    ts = [] := by
  rcases hn with rfl | rfl
  · exact (ws_some h).1
  · obtain ⟨b, r', hb, hm, hr⟩ := inv_ref h
    rw [Pkg02Markup02.rule_ws] at hb; cases hb
    cases r' with
    | none => exact absurd hr (by simp)
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, hr⟩ := hr
      obtain ⟨_, _, _, _, h1, h2, h3⟩ := inv_seq_some (inv_plus hm)
      rw [(Pkg02Markup02.cls_some h1).2.1, (Pkg02Markup02.star_cls h2).1] at h3
      rw [hr, h3, Grammar.node, show grammar.hidden 1 = true by decide +kernel]; rfl

theorem ends_sound {e : Expr} : ∀ {T i Γ j Γ' ts}, MatchT grammar S X e i Γ (some (j, Γ', ts)) →
    (T = true → S[j]? = some 123) → ends e T = true → ∀ n a b us, .node n a b us ∈ ts →
      (n = NT.Fragment ∨ n ∈ tails) → S[b]? = some 123 := by
  induction e with
  | seq a b iha ihb =>
    intro T i Γ j Γ' ts h hT he n x y us hm hn
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some h
    simp only [ends, Bool.and_eq_true] at he
    rcases List.mem_append.mp hm with hm | hm
    · exact iha h1 (fun h => lead_sound h2 rfl hT h) he.1 n x y us hm hn
    · exact ihb h2 hT he.2 n x y us hm hn
  | choice a b iha ihb =>
    intro T i Γ j Γ' ts h hT he n x y us hm hn
    simp only [ends, Bool.and_eq_true] at he
    rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨-, h1⟩
    · cases hq; exact iha h1 hT he.1 n x y us hm hn
    · exact ihb h1 hT he.2 n x y us hm hn
  | opt a iha =>
    intro T i Γ j Γ' ts h hT he n x y us hm hn
    generalize hr : some (j, Γ', ts) = r at h
    cases h with
    | optOk h => rw [← hr] at h; exact iha h hT he n x y us hm hn
    | optNone => cases hr; cases hm
  | ref m =>
    intro T i Γ j Γ' ts h hT he n x y us hm hn
    cases hh : grammar.hidden m with
    | false =>
      obtain ⟨cs, rfl⟩ := ref_some hh h
      cases List.mem_singleton.mp hm
      have : (m == NT.Fragment || tails.contains m) = true := by
        rcases hn with rfl | hn
        · rfl
        · rw [Bool.or_eq_true]; exact .inr (List.contains_iff_mem.mpr hn)
      simp only [ends, this, ite_true] at he
      exact hT he
    | true =>
      have : m = 0 ∨ m = 1 := by
        unfold ends at he
        split at he
        · rename_i h1
          simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
          rcases h1 with rfl | h1
          · exact absurd hh (by decide +kernel)
          · simp only [tails, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hh (by decide +kernel)
        · simpa [hh] using he
      rw [hidden_nil this h] at hm; cases hm
  | ext x =>
    intro T i Γ j Γ' ts h hT he n a y us hm hn
    generalize hr : some (j, Γ', ts) = r at h
    cases h with
    | ext =>
      cases hx : X x i with
      | none => rw [hx] at hr; cases hr
      | some q => rw [hx] at hr; cases hr; cases List.mem_singleton.mp hm
  | lit cs ci => intro T i Γ j Γ' ts h _ _ n a y us hm; rw [(lit_some h).2.2.2] at hm; cases hm
  | cls neg rs => intro T i Γ j Γ' ts h _ _ n a y us hm; rw [(Pkg02Markup02.cls_some h).2.1] at hm; cases hm
  | any =>
    intro T i Γ j Γ' ts h _ _ n a y us hm
    have := inv_any h
    cases hx : anyStep S i with
    | none => rw [hx] at this; cases this
    | some q => rw [hx] at this; cases this; cases hm
  | and e => intro T i Γ j Γ' ts h _ _ n a y us hm; rw [(and_some h).2.2] at hm; cases hm
  | not e => intro T i Γ j Γ' ts h _ _ n a y us hm; rw [(Pkg02Markup02.not_some h).2] at hm; cases hm
  | _ => intro T i Γ j Γ' ts h _ he; simp [ends] at he

/-- The check of the productions of blocks, by the kernel. -/
theorem blocks_check : (blockRules.all fun n => ends (grammar.rules[n]?.getD .any) (tails.contains n)) = true := by
  decide +kernel

theorem tails_check : ((List.range grammar.rules.size).all fun n =>
    blockRules.contains n || avoids grammar (tails.map .nt) 1 (grammar.rules[n]?.getD .any)) = true := by
  decide +kernel

theorem rule_lt {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) : n < grammar.rules.size :=
  (Array.getElem?_eq_some_iff.mp hb).1

/-- The parts of a parse tree: the root and the children of parts. -/
inductive Part (root : PNode) : PNode → Prop
  | root : Part root root
  | child {n i j cs c} : Part root (.node n i j cs) → c ∈ cs → Part root c

/-- What is known of a part of a parse tree. -/
def PartOk (S : Array Nat) (X : Ext) : PNode → Prop
  | .node n i j cs => Matched S X n i j cs ∧ (n ∈ tails → S[j]? = some 123)
  | .ext .. => True

theorem part_ok {root : PNode} (h : Tree (Matched S X) root) (hr : ∀ n ∈ tails, root.label ≠ .nt n) {t : PNode}
    (hp : Part root t) : Tree (Matched S X) t ∧ PartOk S X t := by
  induction hp with
  | root =>
    refine ⟨h, ?_⟩
    cases h with
    | node hm _ => exact ⟨hm, fun hn => absurd rfl (hr _ hn)⟩
    | ext => trivial
  | @child n i j cs c _ hc ih =>
    obtain ⟨h1, h2⟩ := ih
    cases h1 with
    | node hm hcs =>
    have hcc := hcs c hc
    refine ⟨hcc, ?_⟩
    cases hcc with
    | ext => trivial
    | @node m a b us hm' _ =>
    refine ⟨hm', fun hmt => ?_⟩
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
    have hk := List.all_eq_true.mp tails_check n (List.mem_range.mpr (rule_lt hb))
    simp only [Bool.or_eq_true, List.contains_iff_mem, hb, Option.getD_some] at hk
    rcases hk with hk | hk
    · have := List.all_eq_true.mp blocks_check n hk
      rw [hb, Option.getD_some] at this
      exact ends_sound hx (fun h => h2.2 (List.contains_iff_mem.mp h)) this m a b us hc (.inr hmt)
    · have := MatchT.avoids hx 1 _ _ _ rfl hk
      have h3 := List.any_eq_false.mp this _ hc
      exact absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨m, hmt, rfl⟩)) h3

/-- **A fragment of a block ends in front of `{`** (sec-blocks-syntax). -/
theorem block_follow {n i j cs} (h : PartOk S X (.node n i j cs)) (hn : n ∈ blockRules) {a b us}
    (hc : .node NT.Fragment a b us ∈ cs) : S[b]? = some 123 := by
  obtain ⟨⟨e, Γ, Γ', hb, hx⟩, h2⟩ := h
  have := List.all_eq_true.mp blocks_check n hn
  rw [hb, Option.getD_some] at this
  exact ends_sound hx (fun h => h2 (List.contains_iff_mem.mp h)) this _ a b us hc (.inl rfl)

/-! ## The nodes of a list -/

variable {C : Ctx}

/-- `Build.node` without the condition that the parse tree is complete. -/
def nodeD (C : Ctx) (t : PNode) : Node := if h : Ok t then node C t h else emptyText t.start t.stop

theorem nodeD_eq {t : PNode} (h : Ok t) : nodeD C t = node C t h := by unfold nodeD; rw [dite_eq_left h]

theorem picks_map {β : Type} (ls : List Label) (f : PNode → β) (cs : Forest) :
    (picks ls cs).map (fun c => f c.1) = (cs.filter fun c => ls.contains c.label).map f := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold picks
    simp only
    split
    · rename_i hc
      rw [List.filter_cons, ite_eq_left hc, List.map_cons, List.map_cons, List.map_map, ← ih]; rfl
    · rename_i hc
      rw [List.filter_cons, ite_eq_right hc, List.map_map, ← ih]; rfl

/-- The labels of the nodes of a fragment. -/
def nodeLabels : List Label := [.nt NT.Node, .nt NT.RegularElementOmittedEnd]

/-- `Build.nodes` constructs every node of the list, in order. -/
theorem nodes_eq {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) :
    nodes C (.node n i j cs) h = (cs.filter fun c => nodeLabels.contains c.label).map (nodeD C) := by
  rw [nodes.eq_def]
  simp only
  rw [← picks_map nodeLabels (nodeD C) cs]
  unfold nodeLabels
  rw [← List.attach_map_subtype_val (picks [.nt NT.Node, .nt NT.RegularElementOmittedEnd] cs), List.map_map]
  rw [List.attach_map_subtype_val]
  apply List.map_congr_left
  rintro ⟨⟨c, hm, hc⟩, _⟩ -
  exact (nodeD_eq (child_ok h hm)).symm

end SvelteSyntax.Pkg02Markup03
