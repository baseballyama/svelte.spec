/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: the code of an expression tag whose expression the ECMAScript parser
  does not read (sec-external-expression, sec-expression-tag-syntax), for every source text and inside every open
  construct, whatever the text is.

  `Pkg00Front04.bad_expression` covers the places after the name of a tag. In a plain expression tag the
  farthest failures are where the marker of another tag could be: every block tag, every special tag and the
  closing tag of the open block fail there too, and none of these failures decides the code.
-/
import SvelteSyntax.Pkg00Front05Externals

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg00Front04 (firstCode classifyNote classifyNote_eq keep EndText)
open SvelteSyntax.Pkg10TemplateTags02 (nodeNTs avoids)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j k n t u : Nat} {c : String} {Γ : Env}
  {fs s : Stk} {ex : Expected} {ts : Bool} {κ : Kind}

/-- The nonterminals around the failures at the marker: those around a node, and those that begin with `{`. -/
def markerNTs : List Nat := nodeNTs ++ [70, 76, 78, 85, 88, 19, 86, 89, 90, 91, 92, 93]

/-- A production outside `markerNTs` refers to nonterminals outside `markerNTs` only. -/
theorem markerNTs_closed : (List.range grammar.rules.size).all (fun k => markerNTs.contains k ||
    (grammar.rules[k]?).any (avoids markerNTs)) = true := by decide +kernel

theorem avoids_marker {e a : Expr} {i j : Nat} {Γ Δ : Env} {s : Stk} (h : Chain grammar S X e i Γ s a j Δ) :
    avoids markerNTs e = true → ∀ f ∈ s, f.1 ∉ markerNTs := by
  induction h with
  | here => exact fun _ => by simp
  | capture _ ih | opt _ ih | starIn _ ih | starNext _ _ ih => exact fun h => ih h
  | seqL _ ih | choiceL _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  | seqR _ _ ih | choiceR _ _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | plus _ ih => exact fun h => ih (by simpa [avoids] using h)
  | @call k b i Γ s t q Δ hk _ ih =>
    intro h
    have hn : markerNTs.contains k = false := by simpa [avoids] using h
    have hb := (List.all_eq_true.mp markerNTs_closed) k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
    rw [hn, hk] at hb
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ih (by simpa using hb) f hf
    · rw [List.mem_singleton.mp hf]
      exact fun hm => by rw [List.contains_iff_mem.mpr hm] at hn; cases hn

/-- The frames around one of `markerNTs` are of `markerNTs`. -/
theorem marker_frames {e a : Expr} {i q : Nat} {Γ Δ : Env} {s : Stk} (h : Chain grammar S X e i Γ s a q Δ) :
    ∀ (s₁ s₂ : Stk) (g : Nat × Nat), g.1 ∈ markerNTs → s = s₁ ++ g :: s₂ → ∀ f ∈ s₂, f.1 ∈ markerNTs := by
  induction h with
  | here => intro s₁ s₂ g _ h; simp at h
  | capture _ ih | seqL _ ih | seqR _ _ ih | choiceL _ ih | choiceR _ _ ih | opt _ ih | starIn _ ih
    | starNext _ _ ih | plus _ ih => exact ih
  | @call k b i Γ s t q Δ hk hc ih =>
    intro s₁ s₂ g hg h f hf
    rcases List.eq_nil_or_concat s₂ with rfl | ⟨s₃, g', rfl⟩
    · cases hf
    · have h' : s ++ [(k, i)] = (s₁ ++ g :: s₃) ++ [g'] := by simpa using h
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      rw [List.concat_eq_append] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ih _ _ _ hg h1 f hf
      · rw [List.mem_singleton.mp hf]
        apply Classical.byContradiction
        intro hn
        have hb := (List.all_eq_true.mp markerNTs_closed) k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
        have hn' : markerNTs.contains k = false := by
          cases hc : markerNTs.contains k with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hn
        rw [hn', hk] at hb
        exact avoids_marker hc (by simpa using hb) g (by rw [h1]; simp) hg

/-- What fails where the marker of a tag could be. -/
inductive AtMarker (u : Nat) : Expected → Prop
  | space : AtMarker u .cls
  | lit {cs : List Nat} : AtMarker u (.lit cs 0)
  | expression : AtMarker u (.ext .expression u)
  | declaration : AtMarker u (.ext .lexicalDeclaration u)

/-- A failure at `u`, where the marker of the tag at `t` could be. -/
structure MarkerFail (S : Array Nat) (t u : Nat) (fs : Stk) (ex : Expected) : Prop where
  place : Around u fs ∨ ∃ k, TagCtx S u k t fs
  frames : ∃ k r, k ∈ markerNTs ∧ (fs = (k, t) :: r ∨ ∃ j, fs = (0, j) :: (k, t) :: r)
  what : AtMarker u ex

/-- The failures that are allowed: before `u`, or at `u`. -/
def MarkerAllow (S : Array Nat) (X : Ext) (D : DeclOracle) (t u : Nat) : FailProp := fun fs p ex =>
  (p < u ∨ p = u ∧ MarkerFail S t u fs ex) ∧ DeclOk S X D ex

/-- The failure that decides the code. -/
def MarkerMain (u : Nat) : FailProp := fun _ p ex => p = u ∧ ex = .ext .expression u

theorem marker_low : Low S X D u (MarkerAllow S X D t u) := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

/-- No marker is at `u`: `#`, `:`, `@`, or a `/` that does not begin a comment (sec-expression-tag-syntax). -/
structure NoMarker (S : Array Nat) (u : Nat) : Prop where
  hash : S[u]? ≠ some 35
  colon : S[u]? ≠ some 58
  at_ : S[u]? ≠ some 64
  slash : S[u]? = some 47 → S[u + 1]? = some 47 ∨ S[u + 1]? = some 42

/-- `NoMarker` is the lookahead of `ExpressionTag`. -/
theorem NoMarker.match (h : NoMarker S u) : Match grammar S X (.ref 20) u Γ none := by
  refine .ref (r := none) r20 (.choiceNext (lit_norun (litAt_head h.hash)) (.choiceNext (lit_norun (litAt_head h.colon))
    (.choiceNext (lit_norun (litAt_head h.at_)) ?_)))
  by_cases h47 : S[u]? = some 47
  · refine .seqOk (lit1_run h47) (Match.not (r := some (u + 1 + 1, Γ)) ?_)
    by_cases h2 : S[u + 1]? = some 47
    · exact .choiceOk (lit1_run h2)
    · exact .choiceNext (lit_norun (litAt_head h2)) (lit1_run ((h.slash h47).resolve_left h2))
  · exact .seqFail (lit_norun (litAt_head h47))

section
variable (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hm : NoMarker S u)
include hb hw hm

/-- `Errors.tagAt` finds no tag at `u`, and no `<` is before it. -/
theorem marker_tagAt : tagAt S u = none ∧ cpAt S (u - 1) ≠ 60 := by
  have htu := hw.1
  have hprev : isAsciiLetter (cpAt S (u - 1)) = false ∧ cpAt S (u - 1) ≠ 35 ∧ cpAt S (u - 1) ≠ 58 ∧ cpAt S (u - 1) ≠ 47 ∧
      cpAt S (u - 1) ≠ 64 ∧ cpAt S (u - 1) ≠ 60 := by
    rcases Nat.lt_or_eq_of_le htu with h | h
    · have h1 := isWs_cpAt.mpr (hw.2.1 (u - 1) (by omega) (by omega))
      generalize cpAt S (u - 1) = c at h1
      simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
      simp only [isAsciiLetter, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · rw [← h, Nat.add_sub_cancel, cpAt_some hb]; decide
  have hk : backWhile S isAsciiLetter S.size u = u :=
    Pkg10TemplateTags02.backWhile_eq _ _ (Nat.le_refl _) (by omega) (fun _ _ _ => by omega) (.inr hprev.1)
  refine ⟨?_, hprev.2.2.2.2.2⟩
  have e1 : cpAt S u ≠ 35 := fun h => hm.hash ((cpAt_iff (by omega)).mp h)
  have e2 : cpAt S u ≠ 58 := fun h => hm.colon ((cpAt_iff (by omega)).mp h)
  have e3 : cpAt S u ≠ 64 := fun h => hm.at_ ((cpAt_iff (by omega)).mp h)
  unfold tagAt
  simp only [hk]
  by_cases h47 : cpAt S u = 47
  · have h1 : cpAt S (u + 1) = 47 ∨ cpAt S (u + 1) = 42 :=
      (hm.slash ((cpAt_iff (by omega)).mp h47)).imp cpAt_some cpAt_some
    split
    · rcases h1 with h1 | h1 <;> simp [h47, h1]
    · simp [hprev]
  · simp [e1, e2, e3, h47, hprev]

omit hb in
theorem marker_block (h : MarkerFail S t u fs ex) (hu : u < S.size) :
    blockCode S X ts u ⟨ex, fs⟩ = none ∧ tagWeak S u ⟨ex, fs⟩ = none ∧ inCommentTag S u ⟨ex, fs⟩ = false := by
  have hex : ex ≠ .notMatched := by cases h.what <;> simp
  have hin : inTag S u ⟨ex, fs⟩ = false := by
    rcases h.place with h | ⟨k, h⟩
    · exact h.outside.inTag
    · unfold inTag
      simp only [h.tag, markerOf_eq hw]
      have : elseIfStart S u = none := by
        unfold elseIfStart
        have : hasAt S u ":else" = false := by
          rw [hasAt_litAt _ (by decide)]; exact litAt_head hm.colon
        simp [this]
      rw [this]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Option.any_none]
      have e1 : decide (u + 5 ≤ u) = false := by simp
      have e2 : decide (u + 6 ≤ u) = false := by simp
      rw [e1, e2]
      simp
  refine ⟨?_, ?_, ?_⟩
  · rcases h.place with h | ⟨k, h⟩
    · exact h.code (.inl hex)
    · rw [h.code hex]; unfold tagStrong; simp [hin]
  · unfold tagWeak eofInClause
    rw [hin]
    have : ¬ u ≥ S.size := by omega
    simp [this]
  · unfold inCommentTag
    simp only
    rcases h.place with h | ⟨k, h⟩
    · cases hr : readTag fs with
      | none => rfl
      | some f => simp only [(content_not_tag (h.outside _ hr)).2.1, Bool.false_and]
    · simp only [h.tag, markerOf_eq hw]
      have : (u == u + 1) = false := by simp
      rw [this, Bool.and_false]

omit hb hw hm in
theorem marker_find (hf : ∀ f ∈ fs, f.1 = 0 ∨ f.1 ∈ markerNTs) {k : Nat} (hk : (0 :: markerNTs).contains k = false) :
    fs.find? (·.1 == k) = none := by
  rw [List.find?_eq_none]
  intro f hf' hc
  rw [beq_iff_eq] at hc
  have : (0 :: markerNTs).contains f.1 = true := by
    rw [List.contains_iff_mem]
    rcases hf f hf' with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  rw [hc, hk] at this; cases this

theorem marker_specific (h : MarkerFail S t u fs ex) (hf : ∀ f ∈ fs, f.1 = 0 ∨ f.1 ∈ markerNTs)
    (hd : Int.declFailCodeInt S X D u = none) (hu : u < S.size) : specificCode S X u ⟨ex, fs⟩ = none := by
  have hfind : ∀ k ∈ [NT.CssNth, NT.CssPseudoArguments, NT.CssComplexSelector,
      NT.CssPseudoComplexSelector, NT.CssPercentage, NT.CssSelectorList, NT.CssValueItem, NT.CssIdentifier,
      NT.EndTag, NT.StartTagItem, NT.Attribute, NT.ComponentStaticAttribute, NT.Css], fs.find? (·.1 == k) = none := by
    intro k hk
    exact marker_find hf (by revert k; decide)
  have h60 : (cpAt S (u - 1) == 60) = false := by simpa using (marker_tagAt hb hw hm).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hfind
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hfind
  have hnm : (ex == Expected.notMatched) = false := by cases h.what <;> rfl
  have he : ¬ u ≥ S.size := by omega
  have ht : tagCode S u ⟨ex, fs⟩ = none := by
    unfold tagCode; rw [(marker_tagAt hb hw hm).1]
  have hdw : ["var", "interface", "enum"].any (fun w => hasAt S u w && !isIdentifierPartAt S X (u + w.length)) = false := by
    have h1 : Int.declStepOneInt S X u = false := by
      cases h1 : Int.declStepOneInt S X u with
      | false => rfl
      | true => unfold Int.declFailCodeInt at hd; simp [h1] at hd
    exact h1
  unfold specificCode
  simp only [he, ite_false, hnm, Bool.false_and, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, h60, hdw,
    Bool.and_false, Option.map_none, Option.any_none, Option.isSome_none, Bool.or_self, ht]
  cases h.what <;> simp

/-- `expression_tag_bad` where the closing tag of an open block does not read the `/` of a comment at `u`: the farthest failures
    are at `u`. -/
theorem expression_tag_plain (hc : κ.isBlock = true → S[u]? ≠ some 47) (hA : Answers S X) (ho : Open S X D t κ) (hx : X .lexicalDeclaration u = none)
    (hd : Int.declFailCodeInt S X D u = none) (hexp : X .expression u = none) (hu : u < S.size) :
    firstCode S X ts D = some "js_parse_error" := by
  obtain ⟨L, Γ, j₀, hat, hκ⟩ := ho
  have htu := hw.1
  have hL : Low S X D u (MarkerAllow S X D t u) := marker_low
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have hfp : extFailPos S u = u := Pkg02Markup01.extFailPos_eq hw.2.2
  have hdk : ∀ {ex : Expected}, (∀ d, ex ≠ .ext .lexicalDeclaration d) → DeclOk S X D ex := fun h => declOk_of h
  -- the white space before the marker
  have sp : ∀ {k : Nat} {s : Stk}, k ∈ markerNTs → Around u ((k, t) :: s) ∨ TagCtx S u k t ((k, t) :: s) →
      MarkerAllow S X D t u ((0, t + 1) :: (k, t) :: s) u .cls := by
    intro k s hk h
    refine ⟨.inr ⟨rfl, ?_, ⟨k, s, hk, .inr ⟨_, rfl⟩⟩, .space⟩, hdk fun _ h => by cases h⟩
    rcases h with h | h
    · exact .inl (h.push (okFrame_other rfl) rfl)
    · exact .inr ⟨k, h.push (okFrame_other rfl) rfl⟩
  have tg : ∀ {k d : Nat} {cs : List Nat} {e : Expr} {s : Stk}, k ∈ markerNTs →
      Around u ((k, t) :: s) ∨ TagCtx S u k t ((k, t) :: s) →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (d :: cs) false) e))) →
      S[u]? ≠ some d → J S X (MarkerAllow S X D t u) (MarkerMain u) s (.ref k) t Γ none false := by
    intro k d cs e s hk h hr hd
    refine .refN hr ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (sp hk h) (by simp)) (.seqNo (.litNo (litStep_none (litAt_head hd)) ?_ (by simp))))).flag (by simp))
    rw [litK_zero hd]
    exact ⟨.inr ⟨rfl, h.imp id fun h => ⟨k, h⟩, ⟨k, s, hk, .inl rfl⟩, .lit⟩, hdk fun _ h => by cases h⟩
  have cx : ∀ {k : Nat} {s : Stk}, Base u s → (k != 64 && k != 13 && (k != 3 && k != 18)) = true → blockTags.contains k = true →
      TagCtx S u k t ((k, t) :: s) := by
    intro k s hs h1 h2
    refine ⟨hs.push (okFrame_lt h1 (by omega)), ?_, .inr (.inr (by
      rw [markerOf_eq hw]; exact fun h => hm.hash ((cpAt_iff (by omega)).mp h)))⟩
    unfold readTag
    rw [List.find?_cons_of_pos (by simp only [h2, Bool.true_or])]
  have node : ∀ s, Around u s → kindOf s = L.kind → J S X (MarkerAllow S X D t u) (MarkerMain u) s (.ref 16) t Γ none true := by
    intro s hs _
    have hs16 : Around u ((16, t) :: s) := hs.push (okFrame_lt rfl (by omega)) rfl
    have hs65 : Around u ((65, t) :: (16, t) :: s) := hs16.push (okFrame_other rfl) rfl
    have hs86 : Around u ((86, t) :: (16, t) :: s) := hs16.push (okFrame_other rfl) rfl
    have x5 : J S X (MarkerAllow S X D t u) (MarkerMain u) ((86, t) :: (16, t) :: s) (.ref 92) t Γ none false := by
      have h92 : Around u ((92, t) :: (86, t) :: (16, t) :: s) := hs86.push (okFrame_other rfl) rfl
      refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
        (jws hw (sp (by decide) (.inl h92)) (by simp)) (.seqNo (.extNo hx ?_ (by simp))))).flag (by simp))
      simp only [parserExternal, ite_true, hfp]
      exact ⟨.inr ⟨rfl, .inl h92, ⟨92, _, by decide, .inl rfl⟩, .declaration⟩, fun q h => by cases h; exact hd⟩
    have x6 : J S X (MarkerAllow S X D t u) (MarkerMain u) ((16, t) :: s) (.ref 19) t Γ none true := by
      have h19 : Around u ((19, t) :: (16, t) :: s) := hs16.push (okFrame_other rfl) rfl
      refine .refN r19 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
        (jws hw (sp (by decide) (.inl h19)) (by simp)) (.seq (h₁ := false) (h₂ := true) (.notOk hm.match)
        (.seqNo (.extNo hexp ?_ ?_))))).flag (by simp))
      · simp only [parserExternal, ite_true, hfp]
        exact ⟨.inr ⟨rfl, .inl h19, ⟨19, _, by decide, .inl rfl⟩, .expression⟩, hdk fun _ h => by cases h⟩
      · intro _
        simp only [parserExternal, ite_true, hfp]
        exact ⟨rfl, rfl⟩
    have sg : ∀ {k : Nat} {cs : List Nat} {e : Expr}, k ∈ [89, 90, 91, 93] →
        grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (64 :: cs) false) e))) →
        J S X (MarkerAllow S X D t u) (MarkerMain u) ((86, t) :: (16, t) :: s) (.ref k) t Γ none false := by
      intro k cs e hk hr
      have key : ∀ k ∈ [89, 90, 91, 93], k ∈ markerNTs ∧ (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true ∧
          (blockTags.contains k && !contents.contains k) = false := by decide
      obtain ⟨h1, h2, h3⟩ := key k hk
      exact tg h1 (.inl (hs86.push (okFrame_other h2) h3)) hr hm.at_
    exact (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb
      (.choiceR (h₁ := false) (h₂ := false) (tg (by decide) (.inr (cx hs65.base rfl rfl)) r66 hm.hash)
        (.choiceR (h₁ := false) (h₂ := false) (tg (by decide) (.inr (cx hs65.base rfl rfl)) r71 hm.hash)
        (.choiceR (h₁ := false) (h₂ := false) (tg (by decide) (.inr (cx hs65.base rfl rfl)) r79 hm.hash)
        (.choiceR (h₁ := false) (h₂ := false) (tg (by decide) (.inr (cx hs65.base rfl rfl)) r77 hm.hash)
          (tg (by decide) (.inr (cx hs65.base rfl rfl)) r87 hm.hash)))))
      ((J.choiceR (h₁ := false) (h₂ := true) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := false) (sg (by decide) r90)
        (.choiceR (h₁ := false) (h₂ := false) (sg (by decide) r89) (.choiceR (h₁ := false) (h₂ := false) (sg (by decide) r91)
        (.choiceR (h₁ := false) (h₂ := false) (sg (by decide) r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)
  have dead : RootDead S X (MarkerAllow S X D t u) (MarkerMain u) := by
    refine (dead_of_at hA ⟨hL, by omega, fun h => by omega⟩ hat).2.2.2 (Nat.le_refl _) ?_
    intro s₁ s₂ s₃ h1 h2 h3
    refine ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) node h1, ?_, rfl⟩
    by_cases hk : L.kind.isBlock = true
    · refine ⟨t, false, false, ?_, ?_, rfl⟩
      · have b67 : Base u ((67, t) :: s₂) := h2.base.push (okFrame_other rfl)
        cases L with
        | ifMain => exact .optNo (.refN r67 (.choiceR (h₁ := false) (h₂ := false)
            (tg (by decide) (.inr (cx b67 rfl rfl)) r68 hm.colon) (tg (by decide) (.inr (cx b67 rfl rfl)) r69 hm.colon)))
        | eachMain => exact .optNo (tg (by decide) (.inr (cx h2.base rfl rfl)) r75 hm.colon)
        | awaitBoth => exact .optNo (.choiceR (h₁ := false) (h₂ := false)
            (.seqNo (tg (by decide) (.inr (cx h2.base rfl rfl)) r82 hm.colon))
            (.seqNo (tg (by decide) (.inr (cx h2.base rfl rfl)) r83 hm.colon)))
        | awaitThen => exact .optNo (tg (by decide) (.inr (cx h2.base rfl rfl)) r82 hm.colon)
        | awaitCatch => exact .optNo (tg (by decide) (.inr (cx h2.base rfl rfl)) r83 hm.colon)
        | _ => exact ⟨rfl, rfl⟩
      · rw [close_eq hk]
        -- the closing tag of the open block
        obtain ⟨hc', -, -⟩ := closer_ctx (S := S) (t := t) hk h3.base
        obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
          cases L <;> first | exact ⟨_, rfl⟩ | cases hk
        have hmem : (closerOf L.kind).1 ∈ markerNTs := by cases L <;> first | decide | cases hk
        exact tg hmem (.inr hc') (hcs ▸ closer_rule hk) (hc (hκ ▸ hk))
    · exact element_end (by simpa using hk) hne (fun _ => by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)
        (fun _ _ => hL.here (by omega)) h3
  obtain ⟨e₀, he, x⟩ := dead
  obtain ⟨r', fl, h1, h2, h3, h4, ⟨y, hy, hmain⟩, h6⟩ := run_of_J hA.sound x
  have hrec := runL_recorded S X (fuel S.size)
  rw [h1] at hrec
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; exact he
  have hdc : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl
  have hfr : ∀ z ∈ fl.fails, ∀ f ∈ z.fail.stack, f.1 = 0 ∨ f.1 ∈ markerNTs := by
    intro z hz
    obtain ⟨k, r, hk, g⟩ := (h4 z hz).frames
    obtain ⟨s', a, q, Δ, hs, hch, -⟩ := hrec z hz
    rw [List.append_nil] at hs
    have key : ∀ s₁, z.fail.stack = s₁ ++ (k, t) :: r → ∀ f ∈ r, f.1 ∈ markerNTs := fun s₁ g =>
      marker_frames hch s₁ r (k, t) hk (by rw [← hs, g])
    intro f hf
    rcases g with g | ⟨j, g⟩
    · have := key [] g
      rw [g] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inr hk
      · exact .inr (this f hf)
    · have := key [(0, j)] g
      rw [g] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inl rfl
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact .inr hk
        · exact .inr (this f hf)
  have hcss : cssEof S fl.toFarthest = none := by
    have : (fl.toFarthest.fails.any fun x => x.stack.any (·.1 == NT.Css)) = false := by
      rw [List.any_eq_false]
      intro x hx
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by simpa [FarthestL.toFarthest] using hx
      rw [List.any_eq_true]
      rintro ⟨f, hf, hf'⟩
      have := marker_find (hfr y hy) (k := NT.Css) (by decide)
      rw [List.find?_eq_none] at this
      exact this f hf hf'
    unfold cssEof
    simp only [this, Bool.not_false, Bool.or_true, ite_true]
  subst h3
  have hcont : ∀ x, contContext S fl.pos x = none := fun x => by unfold contContext; rw [(marker_tagAt hb hw hm).1]
  have hcl : classifyNote S X ts D fl = "js_parse_error" := by
    refine classifyNote_eq ((classifyBlk_eq_int S X ts D fl fun y hy => marker_block hw hm (h4 y hy) hu).trans ?_) (.inl rfl)
    have k2 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y _
      unfold Int.contPrecedence
      rw [hcont]
    have k3 : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail (specificCode S X fl.toFarthest.pos x.fail)).map
        (refineAuto S fl.toFarthest.pos x)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y hy
      rw [show fl.toFarthest.pos = fl.pos from rfl, marker_specific hb hw hm (h4 y hy) (hfr y hy) hd hu]
      unfold fixCont
      rw [hcont]; rfl
    have dflt : ∀ z ∈ fl.fails, (∀ d, defaultCode S X ts fl.pos true z.fail = some d → d = "js_parse_error") ∧
        (z.fail.expected = .ext .expression fl.pos → defaultCode S X ts fl.pos true z.fail ≠ none) := by
      intro z hz
      have e1 := marker_find (hfr z hz) (k := NT.IdentifierStart) (by decide)
      have e2 := marker_find (hfr z hz) (k := NT.Identifier) (by decide)
      have hw' := (h4 z hz).what
      obtain ⟨k, r, hk, g⟩ := (h4 z hz).frames
      have hk1 : (k == NT.RequiredWhiteSpace) = false := by
        cases h : (k == NT.RequiredWhiteSpace) with
        | false => rfl
        | true => rw [beq_iff_eq] at h; subst h; exact absurd hk (by decide)
      generalize z.fail = x at e1 e2 hw' g ⊢
      obtain ⟨ex, st⟩ := x
      simp only at e1 e2 hw' g ⊢
      unfold defaultCode
      simp only [e1, e2, Option.map_none]
      cases hw' with
      | space => rcases g with rfl | ⟨j, rfl⟩ <;> simp [hk1, NT.RequiredWhiteSpace]
      | lit => rcases g with rfl | ⟨j, rfl⟩ <;> simp
      | expression => rcases g with rfl | ⟨j, rfl⟩ <;> simp [parserExternal, extCode]
      | declaration => rcases g with rfl | ⟨j, rfl⟩ <;> simp [parserExternal, extCode]
    unfold Int.classifyInt
    rw [hdc, hcss, k2]
    simp only
    unfold Int.classifyRest
    simp only [hcss, k3]
    cases h7 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.toFarthest.pos true) with
    | some d =>
      obtain ⟨x, hx, hxd⟩ := List.exists_of_findSome?_eq_some h7
      obtain ⟨z, hz, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by simpa [FarthestL.toFarthest] using hx
      exact (dflt z hz).1 d hxd
    | none =>
      rw [List.findSome?_eq_none_iff] at h7
      exact absurd (h7 _ (by simp only [FarthestL.toFarthest]; exact List.mem_map_of_mem hy)) ((dflt y hy).2 hmain)
  unfold firstCode
  rw [h1]
  simp only [hr, hcl, Bool.false_eq_true, ite_false]

/-- A failure at the second code point of a comment, in the closing tag of the open block. -/
def CommentFail (S : Array Nat) (t u : Nat) (fs : Stk) (ex : Expected) : Prop :=
  ∃ k cs, closers.contains k = true ∧ TagCtx S (u + 1) k t fs ∧ ex = .lit cs 1

/-- `expression_tag_plain` in the content of a block, where a comment begins at `u`: the closing tag of the block is read up to
    the `/` of the comment, one code point further than the expression. -/
theorem expression_tag_comment (hc : κ.isBlock = true) (h47 : S[u]? = some 47) (hA : Answers S X) (ho : Open S X D t κ)
    (hx : X .lexicalDeclaration u = none) (hd : Int.declFailCodeInt S X D u = none) (hexp : X .expression u = none) :
    firstCode S X ts D = some "js_parse_error" := by
  obtain ⟨L, Γ, j₀, hat, hκ⟩ := ho
  subst hκ
  have htu := hw.1
  have h2 := hm.slash h47
  let P : FailProp := fun fs p ex => (p < u + 1 ∨ p = u + 1 ∧ CommentFail S t u fs ex) ∧ DeclOk S X D ex
  let T : FailProp := fun fs p ex => p = u + 1 ∧ CommentFail S t u fs ex
  have hL : Low S X D (u + 1) P := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have hfp : extFailPos S u = u := Pkg02Markup01.extFailPos_eq hw.2.2
  have tg : ∀ {k c' : Nat} {cs : List Nat} {e : Expr} {s' : Stk}, S[u]? ≠ some c' →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c' :: cs) false) e))) →
      J S X P T s' (.ref k) t Γ none false :=
    fun h hk => .refN hk (tag_marker hL hb hw h (by omega))
  have node : ∀ s, Around (u + 1) s → kindOf s = L.kind → J S X P T s (.ref 16) t Γ none false := by
    intro s _ _
    have x5 : J S X P T ((86, t) :: (16, t) :: s) (.ref 92) t Γ none false := by
      refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
        (jws hw (hL.cls (by omega)) (by simp)) (.seqNo (.extNo hx ?_ (by simp))))).flag (by simp))
      simp only [parserExternal, ite_true, hfp]
      exact hL.low _ _ _ (by omega) (fun q h => by cases h; exact hd)
    have x6 : J S X P T ((16, t) :: s) (.ref 19) t Γ none false := by
      refine .refN r19 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
        (jws hw (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := false) (.notOk hm.match)
        (.seqNo (.extNo hexp ?_ (by simp)))))).flag (by simp))
      simp only [parserExternal, ite_true, hfp]
      exact hL.low _ _ _ (by omega) (fun q h => by cases h)
    exact (node_of_block (h₁ := false) (h₂ := false) hL (by omega) hb
      (.choiceR (h₁ := false) (h₂ := false) (tg hm.hash r66) (.choiceR (h₁ := false) (h₂ := false) (tg hm.hash r71)
        (.choiceR (h₁ := false) (h₂ := false) (tg hm.hash r79) (.choiceR (h₁ := false) (h₂ := false)
          (tg hm.hash r77) (tg hm.hash r87)))))
      ((J.choiceR (h₁ := false) (h₂ := false) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r90)
        (.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r89) (.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r91)
        (.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)
  have dead : RootDead S X P T := by
    refine (dead_of_at hA ⟨hL, by omega, fun h => by omega⟩ hat).2.2.2 (Nat.le_refl _) ?_
    intro s₁ s₂ s₃ h1 h2' h3
    refine ⟨t, false, true, content_ends hne (fun _ _ _ => hL.here (by omega)) node h1, ?_, rfl⟩
    refine ⟨t, false, true, clauses_no hL hb hw (by omega) hm.colon s₂, ?_, rfl⟩
    rw [close_eq hc]
    obtain ⟨hc', -, hcl⟩ := closer_ctx (S := S) (t := t) hc h3.base
    obtain ⟨d, cs, hcs, hd'⟩ : ∃ d cs, (closerOf L.kind).2 = 47 :: d :: cs ∧ 97 ≤ d := by
      cases L <;> first | exact ⟨_, _, rfl, by decide⟩ | cases hc
    have hno : S[u + 1]? ≠ some d := by
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp <;> omega
    have hl : litAt S false (47 :: d :: cs) u = false := by
      cases h : litAt S false (47 :: d :: cs) u with
      | false => rfl
      | true => exact absurd (litAt_get h 1 (by simp)) hno
    have hk1 : litFailAt S (47 :: d :: cs) false u = 1 := by
      unfold litFailAt
      have e0 : litAt S false [47] u = true := litAt_cons.mpr ⟨h47, rfl⟩
      have e1 : litAt S false [47, d] u = false := by
        cases h : litAt S false [47, d] u with
        | false => rfl
        | true => exact absurd (litAt_get h 1 (by simp)) hno
      rw [List.length_cons, List.length_cons, List.range_succ_eq_map, List.range_succ_eq_map]
      simp [e0, e1]
    have hK : litK S (((closerOf L.kind).1, t) :: s₃) (47 :: d :: cs) false u = 1 := by
      rw [show litK S (((closerOf L.kind).1, t) :: s₃) (47 :: d :: cs) false u = litFailAt S (47 :: d :: cs) false u by
        simp [litK, hc'.base.style], hk1]
    refine .refN (hcs ▸ closer_rule hc) ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
      (jws hw (hL.cls (by omega)) (by simp)) (.seqNo (.litNo (litStep_none hl) ?_ ?_)))).flag (by simp)) <;> rw [hK]
    · exact ⟨.inr ⟨rfl, _, _, hcl, hc', rfl⟩, declOk_of fun _ h => by cases h⟩
    · exact fun _ => ⟨rfl, _, _, hcl, hc', rfl⟩
  obtain ⟨e₀, he, x⟩ := dead
  obtain ⟨r', fl, h1, h2', h3, h4, ⟨y, hy, hmain⟩, h6⟩ := run_of_J hA.sound x
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2'.1]; exact he
  have hdc : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl
  have hcom : Pkg09ControlFlow01.commentAt S u = true := by
    unfold Pkg09ControlFlow01.commentAt
    rcases h2 with h2 | h2 <;> simp [cpAt_some h2]
  have hin : ∀ {x : Failure}, CommentFail S t u x.stack x.expected → inTag S fl.pos x = false ∧
      blockCode S X ts fl.pos x = none ∧ tagWeak S fl.pos x = none ∧ inCommentTag S fl.pos x = true := by
    rintro ⟨ex, fs⟩ ⟨k, cs, hk, hx, hex⟩
    simp only at hx hex
    subst hex
    have hnb : ∀ k ∈ closers, blocks.contains k = false ∧ [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse,
      NT.AwaitBlockThen, NT.AwaitBlockCatch].contains k = false := by decide
    have hi : inTag S fl.pos ⟨.lit cs 1, fs⟩ = false := by
      unfold inTag
      simp only [hx.tag, markerOf_eq hw, hk, hcom, Bool.or_true, Bool.true_and, Bool.not_true, Bool.and_false, ite_true]
    refine ⟨hi, ?_, ?_, ?_⟩
    · rw [h3, hx.code (by simp)]; unfold tagStrong; rw [← h3, hi]; rfl
    · unfold tagWeak eofInClause
      rw [hi]
      simp only [hx.tag, (hnb k (List.contains_iff_mem.mp hk)).2, Bool.false_and, Bool.and_false, Bool.or_self]
      rfl
    · unfold inCommentTag
      simp only [hx.tag, markerOf_eq hw, hk, hcom, h3, beq_self_eq_true, Bool.and_self]
  have hcl : classifyNote S X ts D fl = "js_parse_error" := by
    refine classifyNote_eq ?_ (.inl rfl)
    have k1 : fl.fails.findSome? (fun x => blockCode S X ts fl.pos x.fail) = none :=
      List.findSome?_eq_none_iff.mpr fun z hz => (hin (by have := h4 z hz; exact this)).2.1
    have k2 : fl.fails.findSome? (fun x => tagWeak S fl.pos x.fail) = none :=
      List.findSome?_eq_none_iff.mpr fun z hz => (hin (by have := h4 z hz; exact this)).2.2.1
    have k3 : fl.fails.any (fun x => inCommentTag S fl.pos x.fail) = true :=
      List.any_eq_true.mpr ⟨y, hy, (hin hmain).2.2.2⟩
    unfold classifyBlk
    simp only [hdc, k1, k2, k3, ite_true]
  unfold firstCode
  rw [h1]
  simp only [hr, hcl, Bool.false_eq_true, ite_false]

/-- **notation.syntax-error.js-parse-error** in a plain expression tag (sec-external-expression): in every open construct, where `{`,
    optional white space and a text that the ECMAScript parser does not read as an expression are at `t`, the code is
    `js_parse_error`, whatever the text is and whatever follows; the text can begin with comments. It does
    not begin with a marker of another tag, and it is no declaration (sec-externallexicaldeclaration gives the code
    of those). -/
theorem expression_tag_bad (hA : Answers S X) (ho : Open S X D t κ) (hx : X .lexicalDeclaration u = none)
    (hd : Int.declFailCodeInt S X D u = none) (hexp : X .expression u = none) (hu : u < S.size) :
    firstCode S X ts D = some "js_parse_error" := by
  by_cases h : κ.isBlock = true ∧ S[u]? = some 47
  · exact expression_tag_comment hb hw hm h.1 h.2 hA ho hx hd hexp
  · exact expression_tag_plain hb hw hm (fun h1 h2 => h ⟨h1, h2⟩) hA ho hx hd hexp hu

/-- `Pkg00Front04.expression_tag_end` where a comment begins the content of the tag. -/
theorem expression_tag_end_comment {e v : Nat} (h47 : S[u]? = some 47) (huv : u + 1 < v) (hA : Answers S X) (ho : Open S X D t κ)
    (hx : X .lexicalDeclaration u = none) (hd : Int.declFailCodeInt S X D u = none) (hexp : X .expression u = some e)
    (hv : WsRun S e v) (h125 : S[v]? ≠ some 125) (hE : v < S.size → Pkg00Front04.ExpressionEnd S v) :
    firstCode S X ts D = some "expected_token" := by
  obtain ⟨L, Γ, j₀, hat, -⟩ := ho
  have htu := hw.1
  have h2 := hm.slash h47
  have hs := hA.sound .expression _ _ hexp
  have hvs : v ≤ S.size := by rcases run_le hv with h | h <;> have := hs.2.1 <;> omega
  have hL : Low S X D v (Pkg00Front04.Allow S X D ts none t v) := Pkg00Front04.allow_low
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have hfp : extFailPos S u = u := Pkg02Markup01.extFailPos_eq hw.2.2
  have tg : ∀ {k c' : Nat} {cs : List Nat} {e : Expr} {s' : Stk}, S[u]? ≠ some c' →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (c' :: cs) false) e))) →
      J S X (Pkg00Front04.Allow S X D ts none t v) (Pkg00Front04.Main none v) s' (.ref k) t Γ none false :=
    fun h hk => .refN hk (tag_marker hL hb hw h (by omega))
  have node : ∀ s, Around v s → kindOf s = L.kind →
      J S X (Pkg00Front04.Allow S X D ts none t v) (Pkg00Front04.Main none v) s (.ref 16) t Γ none true := by
    intro s hs' _
    have x5 : J S X (Pkg00Front04.Allow S X D ts none t v) (Pkg00Front04.Main none v) ((86, t) :: (16, t) :: s) (.ref 92) t Γ none false := by
      refine .refN r92 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
        (jws hw (hL.cls (by omega)) (by simp)) (.seqNo (.extNo hx ?_ (by simp))))).flag (by simp))
      simp only [parserExternal, ite_true, hfp]
      exact hL.low _ _ _ (by omega) (fun q h => by cases h; exact hd)
    have y : Pkg00Front04.In S X D ts none t v 19 ((19, t) :: (16, t) :: s) := .tag (by omega) hs'
    have x6 : J S X (Pkg00Front04.Allow S X D ts none t v) (Pkg00Front04.Main none v) ((16, t) :: s) (.ref 19) t Γ none true :=
      .refN r19 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true)
        (jws hw (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := true) (.notOk hm.match)
        (.seq (h₁ := false) (h₂ := true) (.ext hexp) (.seq (h₁ := false) (h₂ := true)
          (y.jws hv (Nat.le_refl _)) ((y.jlitNo h125 (Nat.le_refl _) (by simp)).flag (by simp))))))).flag (by simp))
    exact (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb
      (.choiceR (h₁ := false) (h₂ := false) (tg hm.hash r66) (.choiceR (h₁ := false) (h₂ := false) (tg hm.hash r71)
        (.choiceR (h₁ := false) (h₂ := false) (tg hm.hash r79) (.choiceR (h₁ := false) (h₂ := false)
          (tg hm.hash r77) (tg hm.hash r87)))))
      ((J.choiceR (h₁ := false) (h₂ := true) (.refN r86 ((J.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r90)
        (.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r89) (.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r91)
        (.choiceR (h₁ := false) (h₂ := false) (tg hm.at_ r93) x5)))).flag (by simp))) x6).flag (by simp))).flag (by simp)
  refine Pkg00Front04.code_of_tag (o := none) hA (show t < v by omega) (fun h => (hE h).text) (by simp) hvs ?_
  refine (dead_of_at hA ⟨hL, by omega, fun h => by omega⟩ hat).2.2.2 (Nat.le_refl _) ?_
  intro s₁ s₂ s₃ h1 h2' h3
  refine ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) node h1, ?_, rfl⟩
  by_cases hc : L.kind.isBlock = true
  · refine ⟨t, false, false, clauses_no hL hb hw (by omega) hm.colon s₂, ?_, rfl⟩
    rw [close_eq hc]
    obtain ⟨d, cs, hcs, hd'⟩ : ∃ d cs, (closerOf L.kind).2 = 47 :: d :: cs ∧ 97 ≤ d := by
      cases L <;> first | exact ⟨_, _, rfl, by decide⟩ | cases hc
    have hno : S[u + 1]? ≠ some d := by
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp <;> omega
    have hl : litAt S false (47 :: d :: cs) u = false := by
      cases h : litAt S false (47 :: d :: cs) u with
      | false => rfl
      | true => exact absurd (litAt_get h 1 (by simp)) hno
    refine .refN (hcs ▸ closer_rule hc) (tag_low hL hb hw hl (by omega) ?_)
    have hk1 : litFailAt S (47 :: d :: cs) false u = 1 := by
      unfold litFailAt
      have e0 : litAt S false [47] u = true := litAt_cons.mpr ⟨h47, rfl⟩
      have e1 : litAt S false [47, d] u = false := by
        cases h : litAt S false [47, d] u with
        | false => rfl
        | true => exact absurd (litAt_get h 1 (by simp)) hno
      rw [List.length_cons, List.length_cons, List.range_succ_eq_map, List.range_succ_eq_map]
      simp [e0, e1]
    obtain ⟨hc', -, -⟩ := closer_ctx (S := S) (t := t) hc h3.base
    rw [show litK S (((closerOf L.kind).1, t) :: s₃) (47 :: d :: cs) false u = litFailAt S (47 :: d :: cs) false u by
        simp [litK, hc'.base.style], hk1]
    omega
  · exact element_end (by simpa using hc) hne (fun _ => by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)
      (fun _ _ => hL.here (by omega)) h3
end

end SvelteSyntax.Pkg00Front05
