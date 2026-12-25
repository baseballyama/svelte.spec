/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-02: **decl.invalid-type**
  (sec-externallexicaldeclaration steps 1 and 4), for every source text, inside every open construct
  (`Open`, sec-blocks-syntax-errors).

  The code of a failure of `@LexicalDeclaration` does not depend on the farthest position: the
  classifier reads `FarthestL.decls`, the positions at which `@LexicalDeclaration` failed on the way.
  `Pkg09ControlFlow01.traceL_step` says that each of them is a failure of Match; `decls_kept` is the
  other direction, that no such failure is lost.
-/
import SvelteSyntax.Pkg10TemplateTags02Special
import SvelteSyntax.Pkg10TemplateTags01Externals

namespace SvelteSyntax.Pkg10TemplateTags02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser DeclarationsBy hasAt_iff declWord_iff)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j k n pm t u : Nat} {c : String} {Γ : Env}
  {fs : Stk} {ex : Expected} {XTs : Option Ext} {κ : Kind} {P : Parser}

/-! ## No failure of a declaration is lost -/

/-- What a run from `f` to `f'` over the failures `F` keeps of the failed declarations: the old ones and
    those of `F` (sec-externallexicaldeclaration). -/
def Keeps (f f' : FarthestL) (F : FailProp) : Prop :=
  (∀ d ∈ f.decls, d ∈ f'.decls) ∧ ∀ fs p d, F fs p (.ext .lexicalDeclaration d) → d ∈ f'.decls

theorem Keeps.trans {f f₁ f₂ : FarthestL} {F G : FailProp} (x : Keeps f f₁ F) (y : Keeps f₁ f₂ G) :
    Keeps f f₂ (fun fs p ex => F fs p ex ∨ G fs p ex) :=
  ⟨fun d h => y.1 d (x.1 d h), fun fs p d h => h.elim (fun h => y.1 d (x.2 fs p d h)) (y.2 fs p d)⟩

theorem Keeps.of_iff {f f' : FarthestL} {F G : FailProp} (x : Keeps f f' F)
    (h : ∀ fs p ex, G fs p ex ↔ F fs p ex) : Keeps f f' G :=
  ⟨x.1, fun fs p d k => x.2 fs p d ((h _ _ _).mp k)⟩

theorem add_decls (f : FarthestL) (p : Nat) (x : FailureL) : (f.add p x).decls = f.decls := by
  unfold FarthestL.add
  split
  · rfl
  · split <;> rfl

/-- **Every failure of `@LexicalDeclaration` on the way is in `decls`** (sec-match,
    sec-externallexicaldeclaration): the run of `e` outside lookaheads records the position of every
    failure of `@LexicalDeclaration` at the end of a path of Match from `e`. -/
theorem decls_kept : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : Stk) (f : FarthestL)
    (r : ResL) (f' : FarthestL), traceL grammar S X n e i σ stk false f = (some r, f') →
      Keeps f f' (Fails S X e i σ.1 stk) := by
  intro n
  induction n with
  | zero => intro e i σ stk f r f' h; simp [traceL] at h
  | succ n ih =>
    intro e i σ stk f r f' h
    -- a terminal that is not `@LexicalDeclaration` adds no declaration
    have term : ∀ {t : Expr}, (∀ s t' q Δ, Chain grammar S X t i σ.1 s t' q Δ →
        s = [] ∧ t' = t ∧ q = i ∧ Δ = σ.1) → (∀ d p, ¬ TermFail grammar S X stk σ.1 t i p (.ext .lexicalDeclaration d)) →
        f'.decls = f.decls → Keeps f f' (Fails S X t i σ.1 stk) := by
      intro t hc hn hd
      refine ⟨fun d h => hd ▸ h, fun fs p d k => ?_⟩
      exact absurd ((fails_term hc fs p _).mp k).2 (hn d p)
    cases e with
    | lit cps ci =>
      refine term (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩) (fun d p h => by cases h) ?_
      simp only [traceL] at h
      cases hl : litStep S cps ci i <;> rw [hl] at h <;>
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h <;> rw [← h.2]
      exact add_decls _ _ _
    | cls neg rs =>
      refine term (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩) (fun d p h => by cases h) ?_
      simp only [traceL] at h
      cases hl : clsStep S neg rs i <;> rw [hl] at h <;>
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h <;> rw [← h.2]
      exact add_decls _ _ _
    | any =>
      refine term (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩) (fun d p h => by cases h) ?_
      simp only [traceL] at h
      cases hl : anyStep S i <;> rw [hl] at h <;>
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h <;> rw [← h.2]
      exact add_decls _ _ _
    | backref x =>
      refine term (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩) (fun d p h => by cases h) ?_
      simp only [traceL] at h
      cases hl : backrefStep S σ.1 x i <;> rw [hl] at h <;>
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h <;> rw [← h.2]
      exact add_decls _ _ _
    | ext x =>
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .ext x)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      simp only [traceL] at h
      cases hl : X x i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨fun d h => h, fun fs p d k => ?_⟩
        obtain ⟨-, k⟩ := (hF _ _ _).mp k
        cases k with | ext k2 => rw [hl] at k2; cases k2
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have old : ∀ (g : FarthestL) (d : Nat), d ∈ g.decls ∨ d = i → d ∈ (g.addDecl i).decls := by
          intro g d hd
          unfold FarthestL.addDecl
          split
          · rename_i hc
            rcases hd with hd | rfl
            · exact hd
            · exact List.contains_iff_mem.mp hc
          · simpa using hd
        refine ⟨fun d hd => ?_, fun fs p d k => ?_⟩
        · rw [add_decls]
          split
          · exact old _ _ (.inl hd)
          · exact hd
        · obtain ⟨-, k⟩ := (hF _ _ _).mp k
          cases k
          rw [add_decls]
          exact old _ _ (.inr rfl)
    | ref k =>
      rw [traceL_ref] at h
      cases hb : grammar.rules[k]? with
      | none => rw [hb] at h; simp at h
      | some b =>
        rw [hb] at h
        simp only at h
        rcases hI : traceL grammar S X n b i σ ((k, i) :: stk) false f with ⟨r0, f0⟩
        rw [hI] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hr, rfl⟩ := h
        cases r0 with
        | none => simp at hr
        | some r0 => exact (ih b i σ _ f r0 f0 hI).of_iff (fails_ref hb)
    | capture x e =>
      rw [traceL_capture] at h
      rcases hI : traceL grammar S X n e i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 => exact (ih e i σ stk f r0 f0 hI).of_iff fails_capture
    | seq e₁ e₂ =>
      rw [traceL_seq] at h
      rcases hL : traceL grammar S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have s1 := ih e₁ i σ stk f r1 f1 hL
        have hm1 := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact s1.of_iff (fails_seq_no hm1)
        | some p1 => exact (s1.trans (ih e₂ p1.1 p1.2 stk f1 r f' h)).of_iff (fails_seq_ok hm1)
    | choice e₁ e₂ =>
      rw [traceL_choice] at h
      rcases hL : traceL grammar S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have s1 := ih e₁ i σ stk f r1 f1 hL
        have hm1 := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none => exact (s1.trans (ih e₂ i σ stk f1 r f' h)).of_iff (fails_choice_no hm1)
        | some p1 =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact s1.of_iff (fails_choice_ok hm1)
    | opt e =>
      rw [traceL_opt] at h
      rcases hL : traceL grammar S X n e i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have hf1 : f' = f1 := by cases r1 <;> simp_all
        subst hf1
        exact (ih e i σ stk f r1 f' hL).of_iff fails_opt
    | star e =>
      rw [traceL_star] at h
      have key : ∀ b i σ f r f',
          traceLStar (fun j τ f => traceL grammar S X n e j τ stk false f) b i σ f = (some r, f') →
          Keeps f f' (Fails S X (.star e) i σ.1 stk) := by
        intro b
        induction b with
        | zero => intro i σ f r f' h; simp [traceLStar] at h
        | succ b ihb =>
          intro i σ f r f' h
          simp only [traceLStar] at h
          rcases hL : traceL grammar S X n e i σ stk false f with ⟨r1, f1⟩
          rw [hL] at h
          cases r1 with
          | none => simp at h
          | some r1 =>
            have s1 := ih e i σ stk f r1 f1 hL
            have hm1 := traceL_match (r := r1) (by rw [hL])
            cases r1 with
            | none =>
              simp only [Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact s1.of_iff (fails_star_end hm1)
            | some p1 => exact (s1.trans (ihb p1.1 p1.2 f1 r f' h)).of_iff (fails_star_next hm1)
      exact key n i σ f r f' h
    | plus e =>
      rw [traceL_plus] at h
      exact (ih _ i σ stk f r f' h).of_iff fails_plus
    | and e =>
      refine term (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩) (fun d p h => by cases h) ?_
      rw [traceL_and] at h
      simp only [Prod.mk.injEq] at h
      rw [← h.2]
      exact traceL_look_decls (S := S) (X := X) n e i σ stk f
    | not e =>
      refine term (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩) (fun d p h => by cases h) ?_
      have hd := traceL_look_decls (S := S) (X := X) n e i σ stk f
      rw [traceL_not] at h
      rcases hL : traceL grammar S X n e i σ stk true f with ⟨r0, f0⟩
      rw [hL] at h hd
      simp only [Prod.mk.injEq] at h hd
      rw [← h.2]
      split
      · rw [add_decls]; exact hd
      · exact hd

/-! ## From the failure of the declaration to the code -/

/-- `declaration_tag_invalid_type` -/
def invalidType : String := "declaration_tag_invalid_type"

/-- A failure that is not one of `@LexicalDeclaration` with another code
    (sec-externallexicaldeclaration). -/
def TypeOnly (S : Array Nat) (X : Ext) (D : DeclOracle) : FailProp := fun _ _ ex =>
  ∀ d, ex = .ext .lexicalDeclaration d →
    Int.declFailCodeInt S X D d = none ∨ Int.declFailCodeInt S X D d = some invalidType

/-- The failure of `@LexicalDeclaration` at `u`. -/
def DeclAt (u : Nat) : FailProp := fun _ _ ex => ex = .ext .lexicalDeclaration u

theorem type_low : Low S X D pm (TypeOnly S X D) := ⟨fun _ _ _ _ hd d h => .inl (hd d h)⟩

/-- **The code of a failed declaration is the code of the source text** (decl.invalid-type,
    sec-externallexicaldeclaration): when the grammar does not match the source text, and
    `@LexicalDeclaration` failed on the way with the code `declaration_tag_invalid_type` and with no
    other code, that is the code, wherever the farthest failure is. -/
theorem code_of_decl (hA : Answers S X) (hu : Int.declFailCodeInt S X D u = some invalidType)
    (x : RootDead S X (TypeOnly S X D) (DeclAt u)) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some invalidType := by
  obtain ⟨e, he, x⟩ := x
  obtain ⟨r', hr', hm⟩ := runL_result S X hA.sound
  rcases hrun : runL S X (fuel S.size) with ⟨o, fl⟩
  rw [hrun] at hr'
  simp only at hr'
  subst hr'
  have h1 := hm.det x.run
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h1.1]; exact he
  have hall : ∀ d ∈ fl.decls, Int.declFailCodeInt S X D d = none ∨ Int.declFailCodeInt S X D d = some invalidType := by
    intro d hd
    rcases (traceL_step (S := S) (X := X) _ _ _ _ _ _ _ _ hrun (fun _ => rfl)).2.2.2 d hd with k | ⟨fs, p, k⟩
    · cases k
    · exact x.all _ _ _ k d rfl
  have hmem : u ∈ fl.decls := by
    obtain ⟨fs, p, ex, hf, rfl⟩ := x.hit rfl
    exact (decls_kept _ _ _ _ _ _ _ _ hrun).2 _ _ _ hf
  have hd : Int.declCodeInt S X D fl.decls = some invalidType := by
    unfold Int.declCodeInt
    rcases findSome_all hall with h | h
    · rw [List.findSome?_eq_none_iff] at h
      rw [h u hmem] at hu; cases hu
    · exact h
  have hc : classifyBlk S X XTs.isNone D fl = invalidType := by
    unfold classifyBlk; rw [hd]
  unfold syntaxErrorBlk syntaxErrorBlkWith
  rw [hrun]
  simp only [hr, hc, Bool.false_eq_true, ite_false, Option.map_some]
  rw [tsRetry_other _ (by decide) (by decide)]

/-- The first code point of a text that begins with a word of steps 1 and 2 is a lower case letter
    (sec-externallexicaldeclaration). -/
theorem word_letter (h : Int.declFailCodeInt S X D u = some c) : ∃ d, S[u]? = some d ∧ 97 ≤ d ∧ d ≤ 122 := by
  have key : ∀ w : String, hasAt S u w = true → (w.toList.map Char.toNat).all (· < 0x110000) = true →
      (∃ d ds, w.toList.map Char.toNat = d :: ds ∧ 97 ≤ d ∧ d ≤ 122) → ∃ d, S[u]? = some d ∧ 97 ≤ d ∧ d ≤ 122 := by
    rintro w h1 h2 ⟨d, ds, h3, h4⟩
    rw [hasAt_litAt _ h2, h3] at h1
    exact ⟨d, (litAt_cons.mp h1).1, h4⟩
  have hw : Int.declStepOneInt S X u = true ∨ Int.declWordInt S X u = true := by
    unfold Int.declFailCodeInt at h
    split at h
    · exact .inl ‹_›
    · split at h
      · cases h
      · rename_i hh; exact .inr (by simpa using hh)
  rcases hw with hw | hw
  · obtain ⟨w, hm, h1, -⟩ := (Int.declStepOneInt_iff S X u).mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact key _ h1 (by decide) ⟨_, _, rfl, by decide, by decide⟩
  · obtain ⟨w, hm, h1, -⟩ := (Int.declWordInt_iff S X u).mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact key _ h1 (by decide) ⟨_, _, rfl, by decide, by decide⟩

/-- **A tag that begins with a declaration of another kind** (decl.invalid-type): in every open construct,
    where `@LexicalDeclaration` fails at the content of the tag with `declaration_tag_invalid_type`
    and the text is not an expression tag either, that is the code of the source text. -/
theorem invalid_tag (hA : Answers S X) (ho : Open S X D t κ) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hx : X .lexicalDeclaration u = none) (hc : Int.declFailCodeInt S X D u = some invalidType)
    (hE : ∀ e v, X .expression u = some e → WsRun S e v → S[v]? ≠ some 125) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some invalidType := by
  obtain ⟨L, Γ, j₀, hat, -⟩ := ho
  have htu := hw.1
  obtain ⟨d, hd, hd1, hd2⟩ := word_letter hc
  have hne : ∀ m, m < 97 → S[u]? ≠ some m := fun m h => by rw [hd]; simp; omega
  -- a position after everything that is read here
  obtain ⟨pm, hpm, hE'⟩ : ∃ pm, u < pm ∧ ∀ e, X .expression u = some e → ∃ v, WsRun S e v ∧ v < pm ∧ S[v]? ≠ some 125 := by
    cases he : X .expression u with
    | none => exact ⟨u + 1, by omega, by simp⟩
    | some e =>
      obtain ⟨v, hv⟩ := exists_run (S := S) e
      exact ⟨u + v + 1, by omega, by rintro _ ⟨⟩; exact ⟨v, hv, by omega, hE e v he hv⟩⟩
  have hL : Low S X D pm (TypeOnly S X D) := type_low
  refine code_of_decl hA hc (root_of_node hA ⟨hL, by omega, fun h => by omega⟩ hat hb hw
    (hne _ (by omega)) (hne _ (by omega)) hpm fun s _ => ?_)
  have tg : ∀ {k c' : Nat} {cs : List Nat} {e : Expr} {s' : Stk}, c' < 97 →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c' :: cs) false) e))) →
      J S X (TypeOnly S X D) (DeclAt u) s' (.ref k) t Γ none false :=
    fun h hk => .refN hk (tag_marker hL hb hw (hne _ h) hpm)
  have x5 : J S X (TypeOnly S X D) (DeclAt u) ((86, t) :: (16, t) :: s) (.ref 92) t Γ none true := by
    refine .refN r92 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hw (hL.cls hpm) (by simp)) (.seqNo (.extNo hx ?_ (fun _ => rfl))))).flag (by simp))
    rintro d ⟨⟩
    exact .inr hc
  have h20 : Match grammar S X (.ref 20) u Γ none := by
    refine .ref r20 (.choiceNext (lit_norun (litAt_head (hne _ (by omega)))) (.choiceNext
      (lit_norun (litAt_head (hne _ (by omega)))) (.choiceNext (lit_norun (litAt_head (hne _ (by omega))))
      (.seqFail (lit_norun (litAt_head (hne _ (by omega))))))))
  have x6 : J S X (TypeOnly S X D) (DeclAt u) ((16, t) :: s) (.ref 19) t Γ none false := by
    refine .refN r19 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (hL.cls hpm) (by simp)) (.seq (h₁ := false) (h₂ := false) (.notOk h20) ?_))).flag (by simp))
    cases he : X .expression u with
    | none => exact .seqNo (.extNo he (by rintro d h; cases h) (by simp))
    | some e =>
      obtain ⟨v, hv, hv1, hv2⟩ := hE' e he
      exact (J.seq (h₁ := false) (h₂ := false) (.ext he) (.seq (h₁ := false) (h₂ := false)
        (jws hv (hL.cls hv1) (by simp)) (jlitHead hL hv2 hv1))).flag (by simp)
  exact (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb
    (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r66) (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r71)
      (.choiceR (h₁ := false) (h₂ := false) (tg (by omega) r79) (.choiceR (h₁ := false) (h₂ := false)
        (tg (by omega) r77) (tg (by omega) r87)))))
    ((J.choiceR (h₁ := true) (h₂ := false) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r90)
      (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r89) (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r91)
      (.choiceR (h₁ := false) (h₂ := true) (tg (by omega) r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)

/-! ## decl.invalid-type -/

/-- What the ECMAScript grammar says of the expressions at a word of sec-externallexicaldeclaration, as a
    property of the answers of the parser (sec-external-nonterminals-ecmascript-parser): `var` and
    `enum`, and in strict mode code `interface`, are reserved words, so no Expression begins with
    them; and where a tag that begins with `let`, `const` or `type` is an expression up to its `}`,
    the StatementListItem there is not a statement of another kind (the `}` ends an
    ExpressionStatement, ECMA-262 12.10.1). -/
structure Consistent (S : Array Nat) (X : Ext) (P : Parser) : Prop where
  reserved : ∀ i w, w = "var" ∨ w = "interface" ∨ w = "enum" → WordAt S X i w → X .expression i = none
  statement : ∀ i e v w, w = "let" ∨ w = "const" ∨ w = "type" → WordAt S X i w → X .expression i = some e →
    WsRun S e v → S[v]? = some 125 → P.statement i ≠ .other

/-- **The condition of decl.invalid-type** (sec-externallexicaldeclaration steps 1 and 4): the text at `u`
    begins with the word `var`, `interface` or `enum`; or it begins with the word `let`, `const` or
    `type`, and the StatementListItem parsed there is neither an expression statement nor a `let` or
    `const` declaration (a labeled statement, a type alias, a `const enum`). -/
def OtherDeclaration (S : Array Nat) (X : Ext) (P : Parser) (u : Nat) : Prop :=
  (WordAt S X u "var" ∨ WordAt S X u "interface" ∨ WordAt S X u "enum") ∨
    (WordAt S X u "let" ∨ WordAt S X u "const" ∨ WordAt S X u "type") ∧ P.statement u = .other

theorem declStepOne_iff : Int.declStepOneInt S X i = true ↔
    WordAt S X i "var" ∨ WordAt S X i "interface" ∨ WordAt S X i "enum" := by
  rw [Int.declStepOneInt_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hasAt_iff, WordAt]

/-- **`@LexicalDeclaration` has the code `declaration_tag_invalid_type` exactly under the condition of
    decl.invalid-type** (sec-externallexicaldeclaration steps 1 and 4). -/
theorem invalid_iff : Int.declFailCodeInt S X P.declOracle u = some invalidType ↔ OtherDeclaration S X P u := by
  unfold OtherDeclaration
  rw [← declStepOne_iff, ← declWord_iff]
  unfold Int.declFailCodeInt
  cases h1 : Int.declStepOneInt S X u with
  | true => simp [invalidType]
  | false =>
    cases h2 : Int.declWordInt S X u with
    | false => simp
    | true =>
      unfold Parser.declOracle
      cases P.statement u with
      | fails p =>
        by_cases hp : p ≥ S.size <;> simp [invalidType, hp]
      | _ => simp [invalidType]

/-- **decl.invalid-type**: in every open construct, a tag whose content, after `{` and optional white space,
    begins with a declaration of another kind (`OtherDeclaration`) is rejected with
    `declaration_tag_invalid_type`, whatever follows. -/
theorem invalid_type (hA : Answers S X) (hD : DeclarationsBy S X P) (hC : Consistent S X P)
    (ho : Open S X P.declOracle t κ) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (h : OtherDeclaration S X P u) :
    (syntaxErrorBlk S X XTs P.declOracle).map (·.code) = some "declaration_tag_invalid_type" := by
  refine invalid_tag hA ho hb hw ?_ (invalid_iff.mpr h) ?_
  · rw [hD]
    unfold Pkg10TemplateTags01.externalLexicalDeclaration
    rcases h with h | ⟨-, h⟩
    · simp only [declStepOne_iff.mpr h, ite_true]
    · rw [h]; simp
  · intro e v he hv h125
    rcases h with h | ⟨h, ho⟩
    · rcases h with h | h | h <;> rw [hC.reserved _ _ (by simp) h] at he <;> cases he
    · rcases h with h | h | h <;> exact hC.statement _ _ _ _ (by simp) h he hv h125 ho

end SvelteSyntax.Pkg10TemplateTags02
