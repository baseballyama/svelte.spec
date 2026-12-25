/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-03: a source text is accepted when the
  constructs that are open at a place are read to their ends (if.syntax, each.syntax, key.syntax,
  await.syntax: "MUST accept every block", for a block inside other constructs).

  `Inside` (`Pkg09ControlFlow03Dead.lean`) says that the content of a construct is being read at a
  place. `Within` is `Inside` with what the enclosing constructs still need: `E q k` says that the
  source text is completed when the innermost open construct ends at `k` (`q`: because a start tag
  that closes it stands there). `RestOf` says that the content goes on to its end, the closing
  tag of the construct follows, and the enclosing constructs are completed after it. It speaks only of
  the text from its position on. `complete` proves that the source text is then accepted, through
  every kind of element and block, so a grammar in which the content of one of them could not
  contain a node, or did not read its closing tag after it, would not satisfy it.
-/
import SvelteSyntax.Pkg09ControlFlow03Starts

namespace SvelteSyntax.Pkg09ControlFlow03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 hiding Opened
open SvelteSyntax.Pkg10TemplateTags01 (noStart_sound toT toT_none tag_fails opensWith cps TextAt node_rule block_rule star_step
  topItem litAt_iff)

variable {S : Array Nat} {X : Ext} {Γ Γ' : Env} {i j k b e n a : Nat} {L L' : Level}

section
variable (S : Array Nat) (X : Ext)

/-- The construct `L` whose content ended at `e` ends at `k` (sec-elements-syntax, sec-blocks-syntax):
    its optional clauses and its closing tag are read from `e` to `k`. Nothing follows the content
    of the component root. -/
def TailAt (L : Level) (Γ : Env) (e k : Nat) : Prop :=
  match L.close with
  | none => k = e
  | some c => ∃ m, (match L.clauses with
      | none => m = e
      | some o => Match grammar S X o e Γ (some (m, Γ))) ∧ Match grammar S X c m Γ (some (k, Γ))

/-- The construct is an element whose end tag may be omitted, and at `e` stands a start tag that closes
    it (sec-closed-by-start-tag). -/
def ByStart (L : Level) (Γ : Env) (e : Nat) : Prop :=
  ∃ n p, L = .fam n ∧ Match grammar S X (.ref (NT.RegularElementClosedByLi + n)) e Γ (some p)

/-- **The rest of the source text from `b`**, where the content of `L` is being read: the content goes on
    up to `e`, the construct ends at `k`, and `E` holds of the end. -/
def RestOf (L : Level) (Γ : Env) (E : Prop → Nat → Prop) (b : Nat) : Prop :=
  ∃ e k, Match grammar S X (.ref L.content) b Γ (some (e, Γ)) ∧ TailAt S X L Γ e k ∧ E (ByStart S X L Γ e) k

/-- What an item of the content still needs after the check that it can begin
    (sec-closed-by-start-tag): in the content of an element whose end tag may be omitted, any number of
    elements closed by a start tag, then a node; elsewhere a node. -/
def itemTail : Level → Expr
  | .fam _ => .seq (.star (.ref NT.RegularElementOmittedEnd)) (.ref NT.Node)
  | _ => .ref NT.Node

/-- What the construct `L` needs after a construct in its content ended at `k`. An element closed by a
    start tag is not a node of the content of `.fam n` yet: the item goes on with the element that
    closed it (sec-closed-by-start-tag). Otherwise the content goes on at `k`. -/
def After (L : Level) (Γ : Env) (E : Prop → Nat → Prop) (q : Prop) (k : Nat) : Prop :=
  ((∃ n, L = .fam n) ∧ q ∧ ∃ m, Match grammar S X (itemTail L) k Γ (some (m, Γ)) ∧ RestOf S X L Γ E m) ∨
    ((q → ∀ n, L ≠ .fam n) ∧ RestOf S X L Γ E k)

/-- **`Inside`, with what completes the source text** after the end of the innermost open construct. -/
inductive Within : Level → Env → Nat → Nat → Nat → (Prop → Nat → Prop) → Prop
  | root : Within .root [] 0 0 0 (fun _ k => k = S.size)
  | item {L Γ j₀ b b' E} : Within L Γ j₀ b b E → Match grammar S X L.iter b Γ (some (b', Γ)) →
      Within L Γ j₀ b' b' E
  | omitted {n Γ j₀ b j j' E} : Within (.fam n) Γ j₀ b j E → Enter S X (.fam n) Γ b →
      Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ (some (j', Γ)) → Within (.fam n) Γ j₀ b j' E
  | block {L Γ j₀ b j j' e L' E} : Within L Γ j₀ b j E → Enter S X L Γ b → BlockTag e L' →
      Match grammar S X e j Γ (some (j', Γ)) → Within L' Γ j' j' j' (After S X L Γ E)
  | clause {L Γ j₀ b j' e L' E} : Within L Γ j₀ b b E → ClauseTag e L L' →
      Match grammar S X e b Γ (some (j', Γ)) → Within L' Γ j' j' j' E
  | element {L Γ j₀ b j n a L' E} : Within L Γ j₀ b j E → Enter S X L Γ b → S[j]? = some 60 →
      litAt S false [60, 33, 45, 45] j = false →
      ElementKind S X j Γ L' → Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) →
      Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
        (some (a, (0, slice S (j + 1) n) :: Γ)) → S[a]? = some 62 →
      Within L' ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1) (a + 1) (After S X L Γ E)
  | options {L Γ j₀ b j a E} : Within L Γ j₀ b j E → Enter S X L Γ b →
      Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ (some (j + 15, Γ)) →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      Match grammar S X (.ref NT.StartTag) (j + 15) Γ (some (a, Γ)) → S[a]? = some 62 →
      Within .options Γ (a + 1) (a + 1) (a + 1) (After S X L Γ E)

end

/-- Every place where a fragment is being read has such a completion. -/
theorem Inside.within {j₀ : Nat} (h : Inside S X L Γ j₀ b j) : ∃ E, Within S X L Γ j₀ b j E := by
  induction h with
  | root => exact ⟨_, .root⟩
  | item _ h1 ih => exact ih.imp fun _ h => .item h h1
  | omitted _ h1 h2 ih => exact ih.imp fun _ h => .omitted h h1 h2
  | block _ h1 h2 h3 ih => obtain ⟨E, h⟩ := ih; exact ⟨_, .block h h1 h2 h3⟩
  | clause _ h1 h2 ih => exact ih.imp fun _ h => .clause h h1 h2
  | element _ h1 h2 h3 h4 h5 h6 h7 ih => obtain ⟨E, h⟩ := ih; exact ⟨_, .element h h1 h2 h3 h4 h5 h6 h7⟩
  | options _ h1 h2 h3 h4 h5 ih => obtain ⟨E, h⟩ := ih; exact ⟨_, .options h h1 h2 h3 h4 h5⟩

/-- ... and only the places where a fragment is being read have one. -/
theorem Within.inside {j₀ : Nat} {E} (h : Within S X L Γ j₀ b j E) : Inside S X L Γ j₀ b j := by
  induction h with
  | root => exact .root
  | item _ h1 ih => exact .item ih h1
  | omitted _ h1 h2 ih => exact .omitted ih h1 h2
  | block _ h1 h2 h3 ih => exact .block ih h1 h2 h3
  | clause _ h1 h2 ih => exact .clause ih h1 h2
  | element _ h1 h2 h3 h4 h5 h6 h7 ih => exact .element ih h1 h2 h3 h4 h5 h6 h7
  | options _ h1 h2 h3 h4 h5 ih => exact .options ih h1 h2 h3 h4 h5

/-! ## Match, step by step -/

theorem mand_no {x y : Expr} (h : Match grammar S X x i Γ none) :
    Match grammar S X (.seq (.and x) y) i Γ none := .seqFail (Match.and (r := none) h)

theorem mand {x y : Expr} {p r} (h : Match grammar S X x i Γ (some p)) (h' : Match grammar S X y i Γ r) :
    Match grammar S X (.seq (.and x) y) i Γ r := .seqOk (Match.and (r := some p) h) h'

theorem mref {x : Expr} {m : Nat} (hb : grammar.rules[m]? = some x) (h : Match grammar S X x i Γ (some (j, Γ'))) :
    Match grammar S X (.ref m) i Γ (some (j, Γ)) := Match.ref (r := some (j, Γ')) hb h

theorem mref_no {x : Expr} {m : Nat} (hb : grammar.rules[m]? = some x) (h : Match grammar S X x i Γ none) :
    Match grammar S X (.ref m) i Γ none := Match.ref (r := none) hb h

/-- The end of a sequence that matches may be replaced (sec-match step 7). -/
theorem mgraft {es : List Expr} {x y : Expr} {p : Nat × Env} {r}
    (hg : ∀ i₁ Γ₁, Match grammar S X x i₁ Γ₁ (some p) → Match grammar S X y i₁ Γ₁ r) :
    ∀ {i Γ}, Match grammar S X (seqTo es x) i Γ (some p) → Match grammar S X (seqTo es y) i Γ r := by
  induction es with
  | nil => intro i Γ h; exact hg _ _ h
  | cons a es ih =>
    intro i Γ h
    obtain ⟨j, Γ₁, h1, h2⟩ := seq_some h
    exact .seqOk h1 (ih h2)

/-- After the `}` of a tag. -/
theorem mbrace {y : Expr} {r} (h : Match grammar S X (.lit [125] false) i Γ' (some (j, Γ)))
    (h' : Match grammar S X y j Γ r) : Match grammar S X (.seq (.lit [125] false) y) i Γ' r := .seqOk h h'

/-! ## Blocks -/

theorem byStart_no (h : ∀ n, L ≠ .fam n) : ByStart S X L Γ e = False := by
  apply propext
  constructor
  · rintro ⟨n, _, h1, -⟩; exact h n h1
  · exact False.elim

/-- A tag that opens a block, then the content and the end of the block: a node (sec-blocks-syntax). -/
theorem block_node (hA : Answers S X) {x : Expr} (ht : BlockTag x L) (hm : Match grammar S X x j Γ (some (i, Γ)))
    (hc : Match grammar S X (.ref L.content) i Γ (some (e, Γ))) (hk : TailAt S X L Γ e k) :
    Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) := by
  have four : ∀ {n : BlockName}, Starts S n j → Match grammar S X (.ref n.nt) j Γ (some (k, Γ)) →
      Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) := by
    intro n hs h
    obtain ⟨F, hF⟩ := toT h
    exact (hs.node hA _ hF).toMatch
  have starts : ∀ (n : BlockName) {cs es y}, cps n.word = cs → Match grammar S X (tagExpr cs es y) j Γ (some (i, Γ)) →
      Starts S n j := by
    rintro n _ es y rfl h
    obtain ⟨u, h1, h2, h3, -⟩ := tagExpr_some h
    exact ⟨h1, u, h2, (litAt_iff _ _).mp h3⟩
  have t125 : ∀ {c cs i₁ Γ₁} {y : Expr}, c ≠ 125 → Match grammar S X (.lit [125] false) i₁ Γ₁ (some (i, Γ)) →
      Match grammar S X (.seq (.lit (c :: cs) false) y) i₁ Γ₁ none := by
    intro c cs i₁ Γ₁ y hc h
    exact .seqFail (lit_norun (litAt_head (by rw [(lit1_some h).1]; simpa using fun h => hc h.symm)))
  have env2 : ∀ {cs i₁ Γ₁}, Match grammar S X (seqTo [.lit cs false, .ref 81] (.lit [125] false)) i₁ Γ₁ (some (i, Γ)) → Γ₁ = Γ := by
    intro cs i₁ Γ₁ h
    obtain ⟨_, _, h1, h2⟩ := seq_some h
    obtain ⟨-, -, rfl⟩ := lit_some h1
    obtain ⟨_, _, h3, h4⟩ := seq_some h2
    obtain ⟨rfl, -⟩ := ref_some r81 h3
    exact (lit1_some h4).2.2.symm
  cases ht with
  | ifTag =>
    obtain ⟨m, h1, h2⟩ := hk
    exact four (starts .if_ (by decide) hm) (mref r66 (mgraft (es := [_, _, _, _, _, _])
      (fun _ _ h => mbrace h (.seqOk hc (.seqOk h1 h2))) hm))
  | each =>
    obtain ⟨m, h1, h2⟩ := hk
    exact four (starts .each (by decide) hm) (mref r71 (mgraft (es := [_, _, _, _, _, _, _, _, _, _])
      (fun _ _ h => mbrace h (.seqOk hc (.seqOk h1 h2))) hm))
  | key =>
    obtain ⟨m, rfl, h2⟩ := hk
    exact four (starts .key (by decide) hm) (mref r77 (mgraft (es := [_, _, _, _, _, _])
      (fun _ _ h => mbrace h (.seqOk hc h2)) hm))
  | snippet =>
    obtain ⟨m, rfl, h2⟩ := hk
    have hb : Match grammar S X (.ref 87) j Γ (some (k, Γ)) := mref r87 (mgraft (es := [_, _, _, _, _, _, _, _])
      (fun _ _ h => mbrace h (.seqOk hc h2)) hm)
    obtain ⟨u, h1, h2, h3, -⟩ := tagExpr_some hm
    have ho : ∀ {m s}, opensWith m s = true → differ "#snippet" s = true → Match grammar S X (.ref m) j Γ none :=
      fun ho hd => tag_fails ho h1 h2 (differ_text hd ((litAt_iff _ _).mp h3))
    refine mref (Γ' := Γ) (x := rule16) r16 ?_
    refine .choiceNext (noStart_sound h1 4 _ _ (by decide +kernel)) (.choiceNext (noStart_sound h1 4 _ _ (by decide +kernel))
      (.choiceNext (noStart_sound h1 6 _ _ (by decide +kernel)) (.choiceOk (mref (Γ' := Γ) (x := rule65) r65 ?_))))
    exact .choiceNext (ho (s := "#if") (by decide +kernel) (by decide)) (.choiceNext (ho (s := "#each") (by decide +kernel) (by decide))
      (.choiceNext (ho (s := "#await") (by decide +kernel) (by decide)) (.choiceNext (ho (s := "#key") (by decide +kernel) (by decide)) hb)))
  | await =>
    obtain ⟨m, h1, h2⟩ := hk
    exact four (starts .await (by decide) hm) (mref r79 (mgraft (es := [_, _, _, _, _, _])
      (fun _ _ h => by obtain ⟨-, -, rfl⟩ := lit1_some h; exact mref r80 (.choiceNext (t125 (by decide) h) (.choiceNext (t125 (by decide) h)
        (mbrace h (.seqOk hc (.seqOk h1 h2)))))) hm))
  | awaitThen =>
    obtain ⟨m, h1, h2⟩ := hk
    exact four (starts .await (by decide) hm) (mref r79 (mgraft (es := [_, _, _, _, _, _]) (x := seqTo [_, _] _)
      (fun _ _ h => by cases env2 h; exact mref r80 (.choiceOk (mgraft (es := [_, _]) (fun _ _ h => mbrace h (.seqOk hc (.seqOk h1 h2))) h))) hm))
  | awaitCatch =>
    obtain ⟨m, h1, h2⟩ := hk
    refine four (starts .await (by decide) hm) (mref (Γ' := Γ) r79 (mgraft (es := [_, _, _, _, _, _]) (x := seqTo [_, _] _)
      (fun _ _ h => ?_) hm))
    cases env2 h
    refine mref r80 (.choiceNext ?_ (.choiceOk (mgraft (es := [_, _])
        (fun _ _ h => mbrace h (.seqOk hc (.seqOk h1 h2))) h)))
    obtain ⟨_, _, h3, -⟩ := seq_some h
    exact .seqFail (lit_norun (litAt_head (by rw [(litAt_cons.mp (lit_some h3).1).1]; simp)))

/-- A continuation tag, then the content of the clause and the end of the block: the content before the
    tag ends there, and the block ends at the same place (sec-if-block-syntax, sec-each-block-syntax,
    sec-await-block-syntax). -/
theorem clause_tail (hA : Answers S X) {x : Expr} (ht : ClauseTag x L L') (hm : Match grammar S X x b Γ (some (i, Γ)))
    (hc : Match grammar S X (.ref L'.content) i Γ (some (e, Γ))) (hk : TailAt S X L' Γ e k) :
    Match grammar S X (.ref L.content) b Γ (some (b, Γ)) ∧ TailAt S X L Γ b k ∧ (∀ n, L ≠ .fam n) ∧ ∀ n, L' ≠ .fam n := by
  have hx : ∃ u, S[b]? = some 123 ∧ WsRun S (b + 1) u ∧ S[u]? = some 58 := by
    cases ht <;> (obtain ⟨u, h1, h2, h3, -⟩ := tagExpr_some hm; exact ⟨u, h1, h2, (litAt_cons.mp h3).1⟩)
  obtain ⟨u, hb, hw, hu⟩ := hx
  have hsz := (Array.getElem?_eq_some_iff.mp hu).1
  have hn : Match grammar S X (.ref 16) b Γ none :=
    (node_marker (P := anyFail) (T := anyFail) (D := noDecl) (pm := S.size + 1) (stk := []) hA low hb hw
      (.inr (.inl hu)) (by rw [hu]; simp) (by omega)).run
  have h15 : Match grammar S X (.ref 15) b Γ (some (b, Γ)) := mref r15 (.starDone hn)
  cases ht with
  | elseIf =>
    obtain ⟨m, h1, h2⟩ := hk
    exact ⟨h15, ⟨m, .optOk (mref r67 (.choiceOk (mref r68 (mgraft (es := [_, _, _, _, _, _, _, _])
      (fun _ _ h => mbrace h (.seqOk hc h1)) hm)))), h2⟩, by simp, by simp⟩
  | ifElse =>
    obtain ⟨m, rfl, h2⟩ := hk
    refine ⟨h15, ⟨_, .optOk (mref r67 (.choiceNext (mref_no r68 (mgraft (es := [_, _, _]) (x := seqTo [_] _)
      (fun i₁ Γ₁ h => ?_) hm)) (mref r69 (mgraft (es := [_, _, _, _]) (fun _ _ h => mbrace h hc) hm)))), h2⟩, by simp, by simp⟩
    obtain ⟨i₂, Γ₂, x1, x2⟩ := seq_some h
    obtain ⟨hr, rfl⟩ := ws_some x1
    have h1 := (lit1_some x2).1
    by_cases hws : WsAt S i₁
    · exact .seqOk ((required_iff _ _ _).mpr (.inl ⟨i₂, rfl, hr.lt_iff.mpr hws, hr⟩))
        (.seqFail (lit_norun (litAt_head (by rw [h1]; simp))))
    · exact .seqFail ((required_iff _ _ _).mpr (.inr ⟨rfl, hws⟩))
  | eachElse =>
    obtain ⟨m, rfl, h2⟩ := hk
    exact ⟨h15, ⟨_, .optOk (mref r75 (mgraft (es := [_, _, _, _]) (fun _ _ h => mbrace h hc) hm)), h2⟩, by simp, by simp⟩
  | thenFirst =>
    obtain ⟨m, h1, h2⟩ := hk
    exact ⟨h15, ⟨m, .optOk (.choiceOk (.seqOk (mref r82 (mgraft (es := [_, _, _]) (fun _ _ h => .seqOk h hc) hm)) h1)), h2⟩,
      by simp, by simp⟩
  | thenSecond =>
    obtain ⟨m, rfl, h2⟩ := hk
    exact ⟨h15, ⟨_, .optOk (mref r82 (mgraft (es := [_, _, _]) (fun _ _ h => .seqOk h hc) hm)), h2⟩, by simp, by simp⟩
  | catchFirst =>
    obtain ⟨m, h1, h2⟩ := hk
    obtain ⟨u', h3, h4, h5, -⟩ := tagExpr_some hm
    have no : Match grammar S X (.ref 82) b Γ none := tag_fails (s := ":then") (by decide +kernel) h3 h4
      (differ_text (s := ":catch") (by decide) ((litAt_iff _ _).mp h5))
    exact ⟨h15, ⟨m, .optOk (.choiceNext (.seqFail no) (.seqOk (mref r83 (mgraft (es := [_, _, _])
      (fun _ _ h => .seqOk h hc) hm)) h1)), h2⟩, by simp, by simp⟩
  | catchSecond =>
    obtain ⟨m, rfl, h2⟩ := hk
    exact ⟨h15, ⟨_, .optOk (mref r83 (mgraft (es := [_, _, _]) (fun _ _ h => .seqOk h hc) hm)), h2⟩, by simp, by simp⟩

/-! ## Elements -/

/-- The first code point of a word that the expression matches is not `/`. -/
def noSlash : Expr → Bool
  | .lit (c :: _) false => c != 47
  | .choice a b => noSlash a && noSlash b
  | _ => false

theorem noSlash_sound {x : Expr} {p} (h : noSlash x = true) (hm : Match grammar S X x i Γ (some p)) : S[i]? ≠ some 47 := by
  induction x with
  | lit cs ci =>
    cases cs with
    | nil => simp [noSlash] at h
    | cons c cs =>
      cases ci with
      | true => simp [noSlash] at h
      | false =>
        have := (litAt_cons.mp (lit_some (j := p.1) (Γ₁ := p.2) hm).1).1
        rw [this]; simpa [noSlash] using h
  | choice a b iha ihb =>
    simp only [noSlash, Bool.and_eq_true] at h
    cases hm with
    | choiceOk hm => exact iha h.1 hm
    | choiceNext _ hm => exact ihb h.2 hm
  | _ => simp [noSlash] at h

/-- Where a start tag that closes an element stands, no end tag does (sec-closed-by-start-tag). -/
theorem closedBy_noEnd {n : Fin 10} {p} (h : Match grammar S X (.ref (34 + n.val)) i Γ (some p)) :
    Match grammar S X (.ref 24) i Γ none := by
  obtain ⟨x, y, hr, hs⟩ : ∃ x y, grammar.rules[34 + n.val]? = some (.seq (.lit [60] false) (.seq x y)) ∧ noSlash x = true := by
    match n with
    | 0 => exact ⟨_, _, r34, by decide⟩
    | 1 => exact ⟨_, _, r35, by decide⟩
    | 2 => exact ⟨_, _, r36, by decide⟩
    | 3 => exact ⟨_, _, r37, by decide⟩
    | 4 => exact ⟨_, _, r38, by decide⟩
    | 5 => exact ⟨_, _, r39, by decide⟩
    | 6 => exact ⟨_, _, r40, by decide⟩
    | 7 => exact ⟨_, _, r41, by decide⟩
    | 8 => exact ⟨_, _, r42, by decide⟩
    | 9 => exact ⟨_, _, r43, by decide⟩
  obtain ⟨-, _, h⟩ := ref_some (j := p.1) (Γ₁ := p.2) hr h
  obtain ⟨_, _, h1, h2⟩ := seq_some h
  obtain ⟨-, rfl, rfl⟩ := lit1_some h1
  obtain ⟨_, _, h3, -⟩ := seq_some h2
  refine mref_no r24 (.seqFail (lit_norun ?_))
  cases hl : litAt S false [60, 47] i with
  | false => rfl
  | true => exact absurd (litAt_cons.mp (litAt_cons.mp hl).2).1 (noSlash_sound hs h3)

/-- A nonterminal that does not match fails (sec-grammar-notation-well-formedness). -/
theorem ref_no (hA : Answers S X) {m : Nat} (hn : m < grammar.rules.size) (hi : i ≤ S.size)
    (h : ∀ p, ¬ Match grammar S X (.ref m) i Γ (some p)) : Match grammar S X (.ref m) i Γ none := by
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound hn hi Γ
  cases r with
  | none => exact hr
  | some p => exact absurd hr (h p)

/-- An element that is a node: neither text nor a comment begins at its `<` (sec-fragments-syntax). -/
theorem node_element (hlt : S[j]? = some 60) (hcm : litAt S false [60, 33, 45, 45] j = false)
    (h : Match grammar S X rule21 j Γ (some (k, Γ))) : Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) :=
  mref (Γ' := Γ) (x := rule16) r16 (.choiceNext (noStart_sound hlt 4 _ _ (by decide +kernel))
    (.choiceNext (mref_no r18 (.seqFail (lit_norun hcm))) (.choiceOk (mref (x := rule21) r21 h))))

/-- At a name that does not begin with `svelte:`, no special element begins (sec-special-element-syntax). -/
theorem no_special (hns : litAt S false kSvelte (j + 1) = false) :
    Match grammar S X (.ref 14) j Γ none ∧ Match grammar S X (.ref 118) j Γ none := by
  have w0 : ∀ {w : List Nat}, w.take 8 = 60 :: kSvelte → litAt S false w j = false := by
    intro w hw
    cases hl : litAt S false w j with
    | false => rfl
    | true =>
      rw [← List.take_append_drop 8 w, lit_append, hw] at hl
      rw [(litAt_cons.mp hl.1).2] at hns; cases hns
  have w1 : ∀ {k : Nat} {w x y}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) x)) y) →
      w.take 8 = 60 :: kSvelte → Match grammar S X (.ref k) j Γ none :=
    fun hk hw => mref_no hk (mand_no (.seqFail (lit_norun (w0 hw))))
  exact ⟨mref_no r14 (.seqFail (lit_norun (w0 rfl))), mref_no r118 (.choiceNext (w1 r119 rfl) (.choiceNext (w1 r120 rfl)
    (.choiceNext (w1 r121 rfl) (.choiceNext (w1 r122 rfl) (.choiceNext (w1 r123 rfl) (.choiceNext (w1 r124 rfl)
    (.choiceNext (w1 r127 rfl) (.choiceNext (w1 r128 rfl) (.choiceNext (w1 r129 rfl) (w1 r125 rfl))))))))))⟩

/-- At `<svelte:options`, no other special element begins, whatever its guard. -/
theorem svelte_part (hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j = true) :
    litAt S false kSvelte (j + 1) = true ∧ litAt S false [111, 112, 116, 105, 111, 110, 115] (j + 8) = true := by
  have := (lit_append (u := [60, 115, 118, 101, 108, 116, 101, 58]) (v := [111, 112, 116, 105, 111, 110, 115])).mp hl
  exact ⟨(litAt_cons.mp this.1).2, this.2⟩

/-- At a name of no family, no element with an omitted end tag begins (sec-closed-by-start-tag). -/
theorem omitted_none {n? : Option (Fin 10)} (hlt : S[j]? = some 60) (hn : Names S X (j + 1) Γ n?)
    (hf : ∀ m, n? = some m → Match grammar S X (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content) (.and (.ref (34 + m)))))))
        (j + 1) Γ none) : Match grammar S X (.ref 44) j Γ none := by
  have g : ∀ m : Fin 10, Match grammar S X (.seq (.and (.seq (.lit [60] false) (.seq (famName m) (.ref 23))))
      (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content) (.and (.ref (34 + m))))))))) j Γ none := by
    intro m
    by_cases hm : n? = some m
    · obtain ⟨p, hp⟩ := hn.own m hm
      exact mand (.seqOk (lit1_run hlt) hp) (.seqOk (lit1_run hlt) (hf m hm))
    · exact mand_no (.seqOk (lit1_run hlt) (hn.fam m hm))
  exact mref_no r44 (.choiceNext (g 0) (.choiceNext (g 1) (.choiceNext (g 2) (.choiceNext (g 3) (.choiceNext (g 4)
    (.choiceNext (g 5) (.choiceNext (g 6) (.choiceNext (g 7) (.choiceNext (g 8) (g 9))))))))))

/-- An ordered choice in which the `n`-th alternative is the first that matches (sec-match step 8). -/
theorem fam_pick {f : Fin 10 → Expr} {rest : Expr} {p} (m : Fin 10) (hno : ∀ m', m' ≠ m → Match grammar S X (f m') i Γ none)
    (h : Match grammar S X (f m) i Γ (some p)) :
    Match grammar S X (.choice (f 0) (.choice (f 1) (.choice (f 2) (.choice (f 3) (.choice (f 4) (.choice (f 5)
      (.choice (f 6) (.choice (f 7) (.choice (f 8) (.choice (f 9) rest)))))))))) i Γ (some p) := by
  have go : ∀ (m' : Fin 10) {y}, (m' ≠ m → Match grammar S X y i Γ (some p)) → Match grammar S X (.choice (f m') y) i Γ (some p) := by
    intro m' y hy
    by_cases hm : m' = m
    · subst hm; exact .choiceOk h
    · exact .choiceNext (hno m' hm) (hy hm)
  refine go 0 fun h0 => go 1 fun h1 => go 2 fun h2 => go 3 fun h3 => go 4 fun h4 => go 5 fun h5 => go 6 fun h6 =>
    go 7 fun h7 => go 8 fun h8 => go 9 fun h9 => ?_
  exfalso; simp only [ne_eq, Fin.ext_iff] at *; have := m.2; omega

/-- ... without a last alternative. -/
theorem fam_pick' {f : Fin 10 → Expr} {p} (m : Fin 10) (hno : ∀ m', m' ≠ m → Match grammar S X (f m') i Γ none)
    (h : Match grammar S X (f m) i Γ (some p)) :
    Match grammar S X (.choice (f 0) (.choice (f 1) (.choice (f 2) (.choice (f 3) (.choice (f 4) (.choice (f 5)
      (.choice (f 6) (.choice (f 7) (.choice (f 8) (f 9)))))))))) i Γ (some p) := by
  have go : ∀ (m' : Fin 10) {y}, (m' ≠ m → Match grammar S X y i Γ (some p)) → Match grammar S X (.choice (f m') y) i Γ (some p) := by
    intro m' y hy
    by_cases hm : m' = m
    · subst hm; exact .choiceOk h
    · exact .choiceNext (hno m' hm) (hy hm)
  refine go 0 fun h0 => go 1 fun h1 => go 2 fun h2 => go 3 fun h3 => go 4 fun h4 => go 5 fun h5 => go 6 fun h6 =>
    go 7 fun h7 => go 8 fun h8 => ?_
  obtain rfl : m = 9 := by apply Fin.ext; simp only [ne_eq, Fin.ext_iff] at *; have := m.2; omega
  exact h

/-- **An element whose content and end are read** (sec-elements-syntax, sec-closed-by-start-tag), for every
    kind of element: it is a node; and it is an element with an omitted end tag exactly when a start
    tag that closes it stands after its content, and then it ends there. -/
theorem element_node (hA : Answers S X) (hk : ElementKind S X j Γ L) (hcm : litAt S false [60, 33, 45, 45] j = false)
    (x : Opened S X j n a Γ) (hc : Match grammar S X (.ref L.content) (a + 1) ((0, slice S (j + 1) n) :: Γ)
      (some (e, (0, slice S (j + 1) n) :: Γ))) (ht : TailAt S X L ((0, slice S (j + 1) n) :: Γ) e k) :
    Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) ∧
      (ByStart S X L ((0, slice S (j + 1) n) :: Γ) e → k = e ∧
        Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ (some (k, Γ))) ∧
      (¬ ByStart S X L ((0, slice S (j + 1) n) :: Γ) e →
        Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ none) := by
  have hlt := x.lt
  have hcap : Match grammar S X (.capture 0 (.ref 22)) (j + 1) Γ (some (n, (0, slice S (j + 1) n) :: Γ)) :=
    Match.capture (r := some (n, Γ)) x.name
  have head : ∀ {y r}, Match grammar S X y (a + 1) ((0, slice S (j + 1) n) :: Γ) r →
      Match grammar S X (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.seq (.lit [62] false) y))) (j + 1) Γ r :=
    fun h => .seqOk hcap (.seqOk x.tag (.seqOk (lit1_run x.gt) h))
  have body : ∀ {y r}, Match grammar S X y (a + 1) ((0, slice S (j + 1) n) :: Γ) r →
      Match grammar S X (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
        (.seq (.lit [62] false) y)))) (j + 1) Γ r :=
    fun h => .seqOk hcap (.seqOk x.tag (.choiceNext (lit_norun (litAt_head (by rw [x.gt]; simp)))
      (.seqOk (lit1_run x.gt) h)))
  cases hk with
  | special hsv hopt =>
    obtain ⟨_, rfl, ht⟩ := ht
    have hno := omitted_none (S := S) (X := X) (Γ := Γ) hlt (names_svelte hsv) (by simp)
    refine ⟨node_element hlt hcm ?_, (by rintro ⟨_, _, h, -⟩; cases h), fun _ => hno⟩
    have b126 : Match grammar S X (.ref 126) j Γ (some (k, Γ)) :=
      mref r126 (.seqOk (lit1_run hlt) (body (.seqOk hc ht)))
    have h14 : Match grammar S X (.ref 14) j Γ none := by
      refine mref_no r14 ?_
      cases hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j with
      | false => exact .seqFail (lit_norun hl)
      | true =>
        have h2 := (svelte_part hl).2
        rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ with ⟨⟨p, hp⟩, -⟩ | ⟨-, p, hp⟩
        · cases (Match.seqOk (lit_run h2) hp).det hopt
        · exact .seqOk (lit_run hl) (.seqFail (Match.not (r := some p) hp))
    have step : ∀ {m : Nat} {w : List Nat} {y : Expr},
        grammar.rules[m]? = some (.seq (.and (.seq (.lit w false) (.ref 23))) (.ref 126)) →
        Match grammar S X y j Γ (some (k, Γ)) → Match grammar S X (.choice (.ref m) y) j Γ (some (k, Γ)) := by
      intro m w y hm hy
      cases hl : litAt S false w j with
      | false => exact .choiceNext (mref_no hm (mand_no (.seqFail (lit_norun hl)))) hy
      | true =>
        rcases nameEnd_cases (S := S) (X := X) (j + w.length) Γ with ⟨⟨p, hp⟩, -⟩ | ⟨hp, -⟩
        · exact .choiceOk (mref hm (mand (.seqOk (lit_run hl) hp) b126))
        · exact .choiceNext (mref_no hm (mand_no (.seqOk (lit_run hl) hp))) hy
    have h125 : Match grammar S X (.ref 125) j Γ (some (k, Γ)) :=
      mref r125 (mand (p := (j + 8, Γ)) (.seqOk (lit_run (litAt_cons.mpr ⟨hlt, hsv⟩)) (Match.not (r := none) hopt)) b126)
    exact .choiceNext h14 (.choiceOk (mref (x := rule118) r118 (step r119 (step r120 (step r121 (step r122 (step r123 (step r124
      (step r127 (step r128 (step r129 h125)))))))))))
  | component hns hcn hown =>
    obtain ⟨_, rfl, ht⟩ := ht
    have hno := omitted_none (S := S) (X := X) (Γ := Γ) hlt (names_own hown) (by simp)
    refine ⟨node_element hlt hcm ?_, (by rintro ⟨_, _, h, -⟩; cases h), fun _ => hno⟩
    exact .choiceNext (no_special hns).1 (.choiceNext (no_special hns).2 (.choiceOk (mref r117
      (.seqOk (lit1_run hlt) (mand hcn (body (.seqOk hc ht)))))))
  | @fam m _ hcn hf =>
    obtain ⟨e₂, rfl, ht⟩ := ht
    have hnm := names_fam hf
    obtain ⟨w, hw, hn'⟩ : ∃ w ∈ famWords m, NameIs S X (j + 1) Γ w := by
      rcases (picks_fam (S := S) (X := X) (i := j + 1) (Γ := Γ) m).name with h | ⟨w, hw, hn, -⟩
      · cases h.det hf
      · exact ⟨w, hw, hn⟩
    have hns : litAt S false kSvelte (j + 1) = false := by
      cases hl : litAt S false kSvelte (j + 1) with
      | false => rfl
      | true =>
        exact absurd (litAt_agree hn'.1 hl)
          ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w.take kSvelte.length ≠ kSvelte.take w.length) m w hw)
    have g1 : ∀ {g y : Expr}, Match grammar S X g (j + 1) Γ none →
        Match grammar S X (.seq (.and (.seq (.lit [60] false) g)) y) j Γ none :=
      fun h => mand_no (.seqOk (lit1_run hlt) h)
    have hg := Match.seqOk (lit1_run (X := X) (Γ := Γ) hlt) hf
    have hne : ∀ {m' : Fin 10}, m' ≠ m → some m ≠ some m' := fun h h' => h (Option.some.inj h').symm
    refine ⟨node_element hlt hcm (.choiceNext (no_special hns).1 (.choiceNext (no_special hns).2 (.choiceNext
      (mref_no r117 (.seqOk (lit1_run hlt) (mand_no hcn))) (mref (Γ' := (0, slice S (j + 1) n) :: Γ) (x := rule25) r25 ?_)))), ?_, ?_⟩
    · refine .choiceNext (g1 hnm.void) (.choiceNext (g1 hnm.raw) (.choiceNext (g1 hnm.textarea) ?_))
      exact fam_pick (f := fun m => .seq (.and (.seq (.lit [60] false) (.seq (famName m) (.ref 23)))) (.seq (.lit [60] false)
        (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false) (.seq (.lit [62] false)
          (.seq (.ref (Level.fam m).content) (.choice (.ref 24) (.choice (.and (.ref (34 + m))) (.ref 31)))))))))) m
        (fun m' h => g1 (hnm.fam m' (hne h))) (mand hg (.seqOk (lit1_run hlt) (body (.seqOk hc ht))))
    · rintro ⟨m', p, h, hp⟩
      cases h
      have hke : k = e₂ := by
        have := ht.det (Match.choiceNext (closedBy_noEnd hp) (.choiceOk (Match.and (r := some p) hp)))
        simpa using this
      subst hke
      refine ⟨rfl, mref (Γ' := (0, slice S (j + 1) n) :: Γ) (x := rule44) r44 ?_⟩
      exact fam_pick' (f := fun m => .seq (.and (.seq (.lit [60] false) (.seq (famName m) (.ref 23)))) (.seq (.lit [60] false)
        (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.seq (.lit [62] false)
          (.seq (.ref (Level.fam m).content) (.and (.ref (34 + m))))))))) m
        (fun m' h => g1 (hnm.fam m' (hne h))) (mand hg (.seqOk (lit1_run hlt) (head (.seqOk hc (Match.and (r := some p) hp)))))
    · intro hno
      refine omitted_none hlt hnm ?_
      rintro m' h
      cases h
      refine head (.seqOk hc (Match.and (r := none) (ref_no hA ?_ (Match.bound hA.sound hc (Array.getElem?_eq_some_iff.mp x.gt).1 rfl) fun p hp => hno ⟨m, p, rfl, hp⟩)))
      exact (by decide +kernel : ∀ m : Fin 10, 34 + m.val < grammar.rules.size) m
  | plain h28 =>
    obtain ⟨_, rfl, ht⟩ := ht
    have h28' := ref_none r28 h28
    cases h28' with
    | choiceNext _ h28' =>
    cases h28' with
    | choiceNext h1 h2 =>
    cases h2 with
    | choiceNext hcn hown =>
    have hns : litAt S false kSvelte (j + 1) = false := by
      cases hl : litAt S false kSvelte (j + 1) with
      | false => rfl
      | true => cases (lit_run (X := X) (Γ := Γ) hl).det h1
    have hnm := names_own hown
    have g1 : ∀ {g y : Expr}, Match grammar S X g (j + 1) Γ none →
        Match grammar S X (.seq (.and (.seq (.lit [60] false) g)) y) j Γ none :=
      fun h => mand_no (.seqOk (lit1_run hlt) h)
    have f := fun m => hnm.fam m (by simp)
    refine ⟨node_element hlt hcm (.choiceNext (no_special hns).1 (.choiceNext (no_special hns).2 (.choiceNext
      (mref_no r117 (.seqOk (lit1_run hlt) (mand_no hcn))) (mref (Γ' := (0, slice S (j + 1) n) :: Γ) (x := rule25) r25 ?_)))),
      (by rintro ⟨_, _, h, -⟩; cases h), fun _ => omitted_none hlt hnm (by simp)⟩
    exact .choiceNext (g1 hnm.void) (.choiceNext (g1 hnm.raw) (.choiceNext (g1 hnm.textarea)
      (.choiceNext (g1 (f 0)) (.choiceNext (g1 (f 1)) (.choiceNext (g1 (f 2)) (.choiceNext (g1 (f 3)) (.choiceNext (g1 (f 4))
      (.choiceNext (g1 (f 5)) (.choiceNext (g1 (f 6)) (.choiceNext (g1 (f 7)) (.choiceNext (g1 (f 8)) (.choiceNext (g1 (f 9))
      (.seqOk (lit1_run hlt) (.seqOk (Match.not (r := none) h28) (body (.seqOk hc ht))))))))))))))))

/-- `<svelte:options>` whose content and end tag are read (sec-svelte-options-syntax). -/
theorem options_node (hm : Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ (some (j + 15, Γ)))
    (hst : Match grammar S X (.ref NT.StartTag) (j + 15) Γ (some (a, Γ))) (hgt : S[a]? = some 62)
    (hc : Match grammar S X (.ref 15) (a + 1) Γ (some (e, Γ))) (ht : TailAt S X .options Γ e k) :
    Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) ∧ Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ none := by
  obtain ⟨_, rfl, ht⟩ := ht
  obtain ⟨_, _, h1, h2⟩ := seq_some hm
  obtain ⟨hl, rfl, rfl⟩ := lit_some h1
  have hlt := (litAt_cons.mp hl).1
  refine ⟨node_element hlt ?_ (.choiceOk (mref r14 (.seqOk h1 (.seqOk h2 (.seqOk hst (.choiceNext
    (lit_norun (litAt_head (by rw [hgt]; simp))) (.seqOk (lit1_run hgt) (.seqOk hc ht)))))))),
    omitted_none hlt (names_svelte (svelte_part hl).1) (by simp)⟩
  cases hcm : litAt S false [60, 33, 45, 45] j with
  | false => rfl
  | true => exact absurd (litAt_agree hcm hl) (by decide)

/-! ## The whole source text -/

/-- Where neither `<script` nor `<style` begins an element at the top level, no `script` and no `style`
    element is read (sec-component-syntax). -/
theorem raw_none (he : Match grammar S X (.ref NT.ComponentRawTextStart) b Γ none) :
    Match grammar S X (.ref NT.ScriptElement) b Γ none ∧ Match grammar S X (.ref NT.StyleElement) b Γ none := by
  have he' := ref_none r7 he
  have raw : ∀ {w : List Nat} {y}, (litAt S false w (b + 1) = true → Match grammar S X (.choice (.lit [115, 99, 114, 105, 112, 116] false)
      (.lit [115, 116, 121, 108, 101] false)) (b + 1) Γ (some (b + 1 + w.length, Γ))) →
      Match grammar S X (.seq (.lit (60 :: w) false) (.seq (.not (.ref 8)) y)) b Γ none := by
    intro w y hw
    cases hl : litAt S false (60 :: w) b with
    | false => exact .seqFail (lit_norun hl)
    | true =>
      obtain ⟨h1, h2⟩ := litAt_cons.mp hl
      have hn : Match grammar S X (.not (.ref 8)) (b + 1 + w.length) Γ none := by
        cases he' with
        | seqFail h => cases h.det (lit1_run h1)
        | seqOk h3 h4 =>
          obtain ⟨-, rfl, rfl⟩ := lit1_some h3
          cases h4 with
          | seqFail h => cases h.det (hw h2)
          | seqOk h5 h6 =>
            have := h5.det (hw h2)
            simp only [Option.some.injEq, Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            exact h6
      have e : b + (60 :: w).length = b + 1 + w.length := by simp; omega
      exact .seqOk (lit_run hl) (.seqFail (by rw [e]; exact hn))
  refine ⟨mref_no r9 (raw fun h => .choiceOk (lit_run h)), mref_no r13 (raw fun h => .choiceNext (lit_norun ?_) (lit_run h))⟩
  cases hl : litAt S false [115, 99, 114, 105, 112, 116] (b + 1) with
  | false => rfl
  | true => exact absurd (litAt_agree hl h) (by decide)

/-- An item that can begin is read when the rest of it is (sec-closed-by-start-tag, sec-component-syntax). -/
theorem iter_of_tail {m : Nat} (he : Enter S X L Γ b) (h : Match grammar S X (itemTail L) b Γ (some (m, Γ))) :
    Match grammar S X L.iter b Γ (some (m, Γ)) := by
  cases L with
  | fam n => exact .seqOk (Match.not (r := none) he) h
  | root => exact .choiceNext (raw_none he).1 (.choiceNext (raw_none he).2 (.seqOk (Match.not (r := none) he) h))
  | _ => exact h

/-- When an item is read, the content before it goes on as after it (sec-match step 10). -/
theorem RestOf.item {E} {m : Nat} (hi : Match grammar S X L.iter b Γ (some (m, Γ))) (h : RestOf S X L Γ E m) : RestOf S X L Γ E b := by
  obtain ⟨e, k, h1, h2, h3⟩ := h
  exact ⟨e, k, (Pkg10TemplateTags01.ref_star_step (content_rule L) hi _).mpr h1, h2, h3⟩

theorem itemTail_node (hn : (∃ n, L = .fam n) → Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ none)
    (h : Match grammar S X (.ref NT.Node) j Γ (some (k, Γ))) : Match grammar S X (itemTail L) j Γ (some (k, Γ)) := by
  cases L with
  | fam n => exact .seqOk (.starDone (hn ⟨n, rfl⟩)) h
  | _ => exact h

/-- **The source text is accepted when its rest is read** (if.syntax, each.syntax, key.syntax, await.syntax;
    sec-elements-syntax, sec-blocks-syntax, notation.grammar.whole-input): at every place where a fragment
    is being read, in any construct. The second part is for a place inside an item, after an
    element with an omitted end tag. -/
theorem complete (hA : Answers S X) {j₀ : Nat} {E} (x : Within S X L Γ j₀ b j E) :
    (RestOf S X L Γ E b → ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) ∧
      (Enter S X L Γ b → ∀ m, Match grammar S X (itemTail L) j Γ (some (m, Γ)) → RestOf S X L Γ E m →
        ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) := by
  -- at the beginning of an item, the second part follows from the first
  have same : ∀ {L Γ b E}, (RestOf S X L Γ E b → ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) →
      (RestOf S X L Γ E b → ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) ∧
      (Enter S X L Γ b → ∀ m, Match grammar S X (itemTail L) b Γ (some (m, Γ)) → RestOf S X L Γ E m →
        ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) := by
    intro L Γ b E h
    refine ⟨h, fun he m hm hr => h (hr.item (iter_of_tail he hm))⟩
  -- a construct from `j` to `k`, in the content of `L`
  have node : ∀ {L Γ j k E} {q : Prop}, Match grammar S X (.ref NT.Node) j Γ (some (k, Γ)) →
      (q → Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ (some (k, Γ))) →
      (¬ q → Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ none) → After S X L Γ E q k →
      ∃ m, Match grammar S X (itemTail L) j Γ (some (m, Γ)) ∧ RestOf S X L Γ E m := by
    intro L Γ j k E q hn h1 h2 ha
    rcases ha with ⟨⟨n, rfl⟩, hq, m, hm, hr⟩ | ⟨hq, hr⟩
    · refine ⟨m, ?_, hr⟩
      obtain ⟨_, _, h3, h4⟩ := seq_some hm
      exact .seqOk (.starStep (h1 hq) h3) h4
    · refine ⟨k, itemTail_node (fun ⟨n, hL⟩ => h2 fun h => hq h n hL) hn, hr⟩
  induction x with
  | root =>
    refine same ?_
    rintro ⟨e, k, h1, h2, h3⟩
    cases h3
    cases h2
    exact ⟨_, h1⟩
  | item _ hm ih => exact same fun h => ih.1 (h.item hm)
  | omitted _ he hm ih =>
    refine ⟨ih.1, fun he m h hr => ih.2 he m ?_ hr⟩
    obtain ⟨_, _, h3, h4⟩ := seq_some h
    exact .seqOk (.starStep hm h3) h4
  | block _ he hb hm ih =>
    refine same ?_
    rintro ⟨e, k, h1, h2, h3⟩
    rw [byStart_no (by rintro n rfl; cases hb)] at h3
    have h123 := (by cases hb <;> exact (tagExpr_some hm).elim fun _ h => h.1 : S[_]? = some 123)
    obtain ⟨m, h4, h5⟩ := node (block_node hA hb hm h1 h2) False.elim
      (fun _ => noStart_sound h123 4 _ _ (by decide +kernel)) h3
    exact ih.2 he m h4 h5
  | clause _ hc hm ih =>
    refine same ?_
    rintro ⟨e, k, h1, h2, h3⟩
    obtain ⟨h4, h5, h6, h7⟩ := clause_tail hA hc hm h1 h2
    refine ih.1 ⟨_, k, h4, h5, ?_⟩
    rw [byStart_no h7] at h3
    rw [byStart_no h6]; exact h3
  | element _ he hlt hcm hk hn hst hgt ih =>
    refine same ?_
    rintro ⟨e, k, h1, h2, h3⟩
    obtain ⟨h4, h5, h6⟩ := element_node hA hk hcm ⟨hlt, hn, hst, hgt⟩ h1 h2
    obtain ⟨m, h7, h8⟩ := node h4 (fun h => (h5 h).2) h6 h3
    exact ih.2 he m h7 h8
  | options _ he hm hc hst hgt ih =>
    refine same ?_
    rintro ⟨e, k, h1, h2, h3⟩
    rw [byStart_no (by simp)] at h3
    obtain ⟨h4, h5⟩ := options_node hm hst hgt h1 h2
    obtain ⟨m, h7, h8⟩ := node h4 False.elim (fun _ => h5) h3
    exact ih.2 he m h7 h8

end SvelteSyntax.Pkg09ControlFlow03
