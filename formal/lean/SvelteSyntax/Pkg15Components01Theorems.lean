/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: the requirements of
  sec-component-elements-syntax (component.syntax, component.syntax.end-tag,
  component.syntax.no-implicit-close, component.syntax.unclosed) for every source text, on the
  classifier `syntaxErrorCmp` that `svelte-model ast-component` runs.

  - component.syntax: `component_iff` (Element), `node_iff` (Element), `component_rejected`,
    `slash_code` and `start_eof_code` (Start), `slash_code_ts` and `slash_code_js`;
  - component.syntax.end-tag: `component_iff`, `component_end_tag`, `component_end_tag_other`,
    `component_end_tag_open`, `component_end_tag_component`, `end_tag_in_block`,
    `end_tag_in_block_open`, `component_end_tag_malformed`;
  - component.syntax.no-implicit-close: `component_ends_itself`, `component_end_tag`, `component_closes`;
  - component.syntax.unclosed: `component_unclosed`, `component_unclosed_block`.
-/
import SvelteSyntax.Pkg15Components01Left

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j j₀ k n m a pm t p b c g : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {L L' : Level} {XTs : Option Ext} {w w' : List Nat}

/-! ## A `/` that is not followed by `>` -/

/-- component.syntax: the code of `slash_code` in a component whose script is TypeScript. -/
theorem slash_code_ts (x : Rejected S X none D (.code "expected_token") pm) :
    (syntaxErrorCmp S X none D).map (·.code) = some "expected_token" := x.code_ts fun _ => rfl

/-- component.syntax: the code of `slash_code` in a component whose script is not TypeScript: with
    TypeScript syntax no component element matches there either (`hx'`, `hno`), so the retry of
    notation.syntax-error.ts-retry changes nothing. -/
theorem slash_code_js {XT : Ext} (hA' : Answers S XT) (hU' : Letters S XT)
    (x : Rejected S X (some XT) D (.code "expected_token") pm)
    (hx' : At S XT D t L Γ j₀ b j) (he : Enter S XT L Γ b) (hj : j ≤ t) (hlt : S[j]? = some 60)
    (hc : Match grammar S XT (.ref NT.RegularElementComponentName) (j + 1) Γ (some (k, Γ₁)))
    (hno : ∀ e, ¬ Match grammar S XT (.ref NT.ComponentElement) j Γ (some (e, Γ))) :
    (syntaxErrorCmp S X (some XT) D).map (·.code) = some "expected_token" := by
  refine x.code_js (fun _ => rfl) fun hm => ?_
  obtain ⟨e, he⟩ := component_rejected (XTs := none) hA' hU' hx' he hj hlt hc hno
  rw [(syntaxErrorCmp_none_iff S XT none D hA'.sound).mpr hm] at he
  cases he

/-- After a start tag that stops at a `/` that is not followed by `>`, no component element matches
    (component.syntax). -/
theorem slash_no_match {e : Nat} (hU : Letters S X)
    (hn : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)))
    (hs : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) (some (k, (0, slice S (j + 1) n) :: Γ)))
    (h1 : S[k]? = some 47) (h2 : S[k + 1]? ≠ some 62) :
    ¬ Match grammar S X (.ref NT.ComponentElement) j Γ (some (e, Γ)) := by
  intro h
  obtain ⟨-, n', m, hb, hs', h3⟩ := (component_iff hU).mp h
  cases hb.name.unique hn
  cases hs.det hs'
  rcases h3 with ⟨-, h3, -⟩ | ⟨h3, -⟩
  · exact h2 h3
  · rw [h1] at h3; cases h3

/-! ## End tags -/

/-- An end tag whose name is not `w` does not close an element of the name `w`
    (component.syntax.end-tag). -/
theorem endTag_other (hA : Answers S X) (x : EndTagAt S t w' g) (hw : ∀ c ∈ w, isNameEnd c = false) (hne : w' ≠ w)
    (Γ : Env) : Match grammar S X (.ref NT.EndTag) t ((0, w) :: Γ) none := by
  have ht : t ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp x.lt).1; omega
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := 24)
    (Array.getElem?_eq_some_iff.mp r24).1 ht ((0, w) :: Γ)
  cases r with
  | none => exact hr
  | some q =>
    obtain ⟨-, g', h, -⟩ := (ref24_iff hw).mp hr
    exact absurd (x.endName.symm.trans h.endName) hne

/-- The end of a name is not at the end of `w` in an end tag with another name. -/
theorem mismatched_other (x : EndTagAt S t w' g) (hw : ∀ c ∈ w, isNameEnd c = false) (hne : w' ≠ w) (Γ : Env) :
    Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) ((0, w) :: Γ) none := by
  have hm : Match grammar S X (.backref 0) (t + 2) ((0, w) :: Γ) _ := .backref
  simp only [backrefStep, List.lookup, beq_self_eq_true] at hm
  cases hl : litAt S false w (t + 2) with
  | false => rw [litStep_none hl] at hm; exact .seqFail hm
  | true =>
    rw [litStep_some hl] at hm
    refine .seqOk hm ?_
    rcases nameEnd_cases (S := S) (X := X) (t + 2 + w.length) ((0, w) :: Γ) with ⟨⟨q, hq⟩, -⟩ | ⟨h, -⟩
    · exfalso
      have hg := (Array.getElem?_eq_some_iff.mp x.gt).1
      have h1 := x.space.1
      -- the two names are the same run of code points
      have hr : ∀ {v : List Nat}, litAt S false v (t + 2) = true → (∀ c ∈ v, isNameEnd c = false) →
          Run S (isNameEnd · = false) (t + 2) (t + 2 + v.length) := by
        intro v hv hc r h1 h2
        have := litAt_get hv (r - (t + 2)) (by omega)
        rw [show t + 2 + (r - (t + 2)) = r by omega] at this
        exact ⟨_, this, hc _ (List.getElem_mem _)⟩
      have h2 := stop_unique (fun _ h => h) (fun _ h => h) (hr x.name x.chars) x.stop (hr hl hw) (ref23_stop hq)
        (by omega) (by omega)
      have h3 := litAt_agree x.name hl
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h3
      exact hne h3
    · exact h

/-- The failures at the end tag at `t` have the verdict `endTag t`. -/
theorem atEnd (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47) (hpm : pm = t + 2 ∧ h = false ∨ pm = t + 1 ∧ h = true) :
    AtEnd S X D pm t (Allowed S X D pm (.endTag t)) (Gives S pm (.endTag t)) h := by
  have hle : t + 1 ≤ pm ∧ pm ≤ t + 2 := by omega
  have hd1 : ∀ {cs k}, DeclOk S X D (.lit cs k) := declOk_of fun _ h => by cases h
  have hd2 : DeclOk S X D .cls := declOk_of fun _ h => by cases h
  have hv : ∀ s, verdict S (t + 1) ⟨.cls, (22, t + 1) :: s⟩ = some (.endTag t) := by
    intro s
    rw [verdict_head rfl]
    simp [headVerdict, NT.EndTag, NT.ElementName, h1, h2]
  refine ⟨allowed_low, hle.1, h1, h2, fun f s cs k hf => ⟨?_, hd1⟩, fun s => ⟨⟨?_, hd2⟩, ?_⟩,
    fun s q ex hq hd => ⟨⟨.inr (.inr ⟨by omega, verdict_end hq⟩), declOk_of hd⟩, by omega, verdict_end hq⟩,
    fun s u q hq => ⟨⟨.inr (.inr ⟨by omega, verdict_end_ws hq⟩), hd2⟩, by omega, verdict_end_ws hq⟩⟩
  · by_cases hp : t + 1 < pm
    · exact .inl hp
    · exact .inr (.inl ⟨by omega, verdict_other hf⟩)
  · by_cases hp : t + 1 < pm
    · exact .inl hp
    · exact .inr (.inr ⟨by omega, hv s⟩)
  · intro hh
    refine ⟨?_, hv s⟩
    rcases hpm with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [hh] at h'; cases h'
    · omega

theorem good_end (hpm : t < pm) {v : Verdict} : Good S X D t pm (Allowed S X D pm v) :=
  ⟨allowed_low, by omega, fun h => by omega⟩

/-- **An end tag that closes no open element** (component.syntax.end-tag,
    component.syntax.no-implicit-close): the innermost open construct that is not a regular element
    is a component or special element whose `EndTag` does not match at `t`, or a block, or the
    component root; between it and `</` at `t` there may be regular elements that the end tag leaves
    open (`Left`). The source text is rejected, with the code of the end tag (`endText`). -/
theorem end_tag_rejected (hA : Answers S X) (hU : Letters S X) (hx : At S X D t L Γ j₀ p p)
    (hl : Left S X (Quiet S X D t) t L Γ p) (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47)
    (hL : L = .tagged ∧ Match grammar S X (.ref NT.EndTag) t Γ none ∨ L = .root ∨ L.kind.isBlock = true) :
    Rejected S X XTs D (.endTag t) (t + 1) := by
  have hpt := hl.le hA
  have hts := (Array.getElem?_eq_some_iff.mp h1).1
  rcases hL with ⟨rfl, hE⟩ | hL
  · have x := atEnd (X := X) (D := D) h1 h2 (.inl ⟨rfl, rfl⟩)
    have hG : Good S X D t (t + 2) (Allowed S X D (t + 2) (.endTag t)) := good_end (by omega)
    have hR : Rejected S X XTs D (.endTag t) (t + 2) := by
      refine code_of_level hA hx hpt hG ?_
      intro s₁ s₂ s₃ c1 c2 c3
      have hs := x.star_left hA hU (fun e i Γ r stk hq hs hm => quiet_J hG hs hm hq) hl _ (c1.around j₀)
      exact ⟨t, false, true, hs, ⟨t, false, true, ⟨rfl, rfl⟩, x.noEnd hE, rfl⟩, rfl⟩
    obtain ⟨e, last, h3, h4, h5, h6⟩ := hR
    exact ⟨e, last, h3, by omega, h5, h6⟩
  · have x := atEnd (X := X) (D := D) h1 h2 (.inr ⟨rfl, rfl⟩)
    have hG : Good S X D t (t + 1) (Allowed S X D (t + 1) (.endTag t)) := good_end (by omega)
    refine code_of_level hA hx hpt hG ?_
    intro s₁ s₂ s₃ c1 c2 c3
    have hs := x.star_left hA hU (fun e i Γ r stk hq hs hm => quiet_J hG hs hm hq) hl _ (c1.around j₀)
    refine ⟨t, true, false, hs, ?_, rfl⟩
    have no : ∀ {k : Nat} {e' : Expr} {s : Stk}, grammar.rules[k]? = some (.seq (.lit [123] false) e') →
        J S X (Allowed S X D (t + 1) (.endTag t)) (Gives S (t + 1) (.endTag t)) s (.ref k) t Γ none false :=
      fun hk => brace_no hk (hG.low.here (by omega)) (by rw [h1]; simp)
    have w : ∀ {c : Expr}, L.clauses = none → L.close = some c →
        J S X (Allowed S X D (t + 1) (.endTag t)) (Gives S (t + 1) (.endTag t)) s₃ c t Γ none false →
        EndDead S X (Allowed S X D (t + 1) (.endTag t)) (Gives S (t + 1) (.endTag t)) L s₂ s₃ t Γ false := by
      intro c h1 h2 h3
      exact ⟨t, false, false, by rw [h1]; exact ⟨rfl, rfl⟩, by rw [h2]; exact h3, rfl⟩
    have w2 : ∀ {c c' : Expr}, L.clauses = some (.opt c') → L.close = some c →
        J S X (Allowed S X D (t + 1) (.endTag t)) (Gives S (t + 1) (.endTag t)) s₂ c' t Γ none false →
        J S X (Allowed S X D (t + 1) (.endTag t)) (Gives S (t + 1) (.endTag t)) s₃ c t Γ none false →
        EndDead S X (Allowed S X D (t + 1) (.endTag t)) (Gives S (t + 1) (.endTag t)) L s₂ s₃ t Γ false := by
      intro c c' h1 h2 h3 h4
      exact ⟨t, false, false, by rw [h1]; exact .optNo h3, by rw [h2]; exact h4, rfl⟩
    cases L with
    | root => exact ⟨t, false, false, ⟨rfl, rfl⟩, ⟨by omega, rfl⟩, rfl⟩
    | options => rcases hL with h | h <;> cases h
    | tagged => rcases hL with h | h <;> cases h
    | plain => rcases hL with h | h <;> cases h
    | fam m => rcases hL with h | h <;> cases h
    | ifMain => exact w2 rfl rfl (.refN r67 (.choiceR (h₁ := false) (h₂ := false) (no r68) (no r69))) (no r70)
    | ifElse => exact w rfl rfl (no r70)
    | eachMain => exact w2 rfl rfl (no r75) (no r76)
    | eachElse => exact w rfl rfl (no r76)
    | key => exact w rfl rfl (no r78)
    | snippet => exact w rfl rfl (no r88)
    | awaitBoth => exact w2 rfl rfl (.choiceR (h₁ := false) (h₂ := false) (.seqNo (no r82)) (.seqNo (no r83))) (no r85)
    | awaitThen => exact w2 rfl rfl (no r82) (no r85)
    | awaitCatch => exact w2 rfl rfl (no r83) (no r85)
    | awaitDone => exact w rfl rfl (no r85)

/-- The code of a well-formed end tag that closes no open element. -/
theorem Rejected.end_code (x : Rejected S X XTs D (.endTag t) pm) (y : EndTagAt S t w g) :
    (isVoidWord w = true → (syntaxErrorCmp S X XTs D).map (·.code) = some "void_element_invalid_content") ∧
    (isVoidWord w = false → (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" ∨
      autoWords.contains w = true ∧ ClosedByStart S X (cpsToString w) ∧
        (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag_autoclosed") := by
  obtain ⟨e, last, h1, -, h0, h2⟩ := x
  rw [h1, Option.map_some]
  simp only [Verdict.text] at h2
  rw [y.text] at h2
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · simp only [hv, ite_true] at h2
    rw [h2]; exact congrArg some (tsRetry_other _ (by decide) (by decide))
  · rw [hv] at h2
    cases ha : autoWords.contains w with
    | false =>
      simp only [ha, Bool.false_and, Bool.false_eq_true, ite_false] at h2
      left; rw [h2]; exact congrArg some (tsRetry_other _ (by decide) (by decide))
    | true =>
      cases hl : last.any (fun a => a.tag == cpsToString w) with
      | false =>
        simp only [ha, hl, Bool.and_false, Bool.false_eq_true, ite_false] at h2
        left; rw [h2]; exact congrArg some (tsRetry_other _ (by decide) (by decide))
      | true =>
        simp only [ha, hl, Bool.and_true, Bool.false_eq_true, ite_true, ite_false] at h2
        right; refine ⟨rfl, ?_, ?_⟩
        · cases last with
          | none => cases hl
          | some a => exact beq_iff_eq.mp hl ▸ h0 a rfl
        rw [h2]; exact congrArg some (tsRetry_other _ (by decide) (by decide))

/-! ## Open components -/

/-- **A component is open** (sec-component-elements-syntax): inside the open constructs of `At`, a
    component element with the name `w` and a start tag that ends in `>`; its content begins at `c`.
    `Γ` is the environment around it. -/
structure OpenComponent (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (Γ : Env) (w : List Nat) (c : Nat) :
    Prop where
  ex : ∃ L j₀ b j k n a, At S X D t L Γ j₀ b j ∧ Enter S X L Γ b ∧ S[j]? = some 60 ∧
    Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (k, Γ)) ∧
    Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) ∧ w = slice S (j + 1) n ∧
    Match grammar S X (.ref NT.StartTag) n ((0, w) :: Γ) (some (a, (0, w) :: Γ)) ∧
    Quiet S X D t (.ref NT.StartTag) n ((0, w) :: Γ) ∧ S[a]? = some 62 ∧ c = a + 1

/-- An open component is an open construct of the level `tagged`. -/
theorem OpenComponent.at_ (hU : Letters S X) (x : OpenComponent S X D t Γ w c) :
    At S X D t .tagged ((0, w) :: Γ) c c c ∧ (∀ c ∈ w, isNameEnd c = false) ∧ (∃ c ∈ w, Farc c) ∧ w.head? ≠ some 33 := by
  obtain ⟨L, j₀, b, j, k, n, a, h1, h2, h3, h4, h5, rfl, h6, h7, h8, rfl⟩ := x.ex
  have hb := begin_of hU h3 h4 h5
  refine ⟨.element h1 h2 h3 hb.no_comment (kind_of_comp hU h4) h5 h6 h7 h8, hb.chars, ?_, ?_⟩
  · obtain ⟨q, d, hq1, hq2, hd, hf⟩ := hb.name.far
    have := slice_get (S := S) (i := j + 1) (j := n) (k := q - (j + 1)) (by omega) hb.le_size
    rw [show j + 1 + (q - (j + 1)) = q by omega, hd] at this
    exact ⟨d, List.mem_of_getElem? this, hf⟩
  · intro h
    have h9 := slice_chars (hb.name.run) hb.le_size 33 (List.mem_of_mem_head? h)
    exact h9.2.2 rfl

/-- **component.syntax.end-tag**: an end tag with another name (code point by code point, so with
    another case or other dots) than the innermost open component, that no regular element between
    them has either, is rejected; its code is `element_invalid_closing_tag`, except for the name of a
    void element (markup.void.end-tag) and for the name of the element that a start tag closed last
    (html.autoclose.end-tag-error-autoclosed), which is only possible where a start tag with that name is
    followed by a start tag that closes such an element (`ClosedByStart`). -/
theorem component_end_tag (hA : Answers S X) (hU : Letters S X) (x : OpenComponent S X D t Γ w c)
    (hl : Left S X (Quiet S X D t) t .tagged ((0, w) :: Γ) c) (y : EndTagAt S t w' g) (hne : w' ≠ w) :
    (isVoidWord w' = true → (syntaxErrorCmp S X XTs D).map (·.code) = some "void_element_invalid_content") ∧
    (isVoidWord w' = false → (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" ∨
      autoWords.contains w' = true ∧ ClosedByStart S X (cpsToString w') ∧
        (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag_autoclosed") := by
  obtain ⟨h1, h2, -⟩ := x.at_ hU
  exact (end_tag_rejected hA hU h1 hl y.lt y.slash (.inl ⟨rfl, endTag_other hA y h2 hne Γ⟩)).end_code y

/-- component.syntax.end-tag: the code is exactly `element_invalid_closing_tag` for an end tag
    whose name is neither that of a void element nor one of the names of elements that a start tag
    may close. -/
theorem component_end_tag_other (hA : Answers S X) (hU : Letters S X) (x : OpenComponent S X D t Γ w c)
    (hl : Left S X (Quiet S X D t) t .tagged ((0, w) :: Γ) c) (y : EndTagAt S t w' g) (hne : w' ≠ w)
    (h1 : isVoidWord w' = false) (h2 : autoWords.contains w' = false) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" := by
  rcases (component_end_tag hA hU x hl y hne).2 h1 with h | ⟨h, -⟩
  · exact h
  · rw [h2] at h; cases h

/-- component.syntax.end-tag, "including case and dots", and component.syntax.no-implicit-close: when the
    end tag names another component, for example one whose name differs only in case or in a dotted
    part (`v'` is the name of a component that is open anywhere), the code is
    `element_invalid_closing_tag`. -/
theorem component_end_tag_component {Γ' : Env} {t' c' : Nat} (hA : Answers S X) (hU : Letters S X)
    (x : OpenComponent S X D t Γ w c) (hl : Left S X (Quiet S X D t) t .tagged ((0, w) :: Γ) c)
    (o : OpenComponent S X D t' Γ' w' c') (y : EndTagAt S t w' g) (hne : w' ≠ w) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" := by
  obtain ⟨-, -, ⟨d, hd, hf⟩, h3⟩ := o.at_ hU
  obtain ⟨h1, h2⟩ := word_far hd hf h3
  exact component_end_tag_other hA hU x hl y hne h1 h2

/-- component.syntax.end-tag for every name with a `.`, an uppercase ASCII letter or a code point
    outside ASCII. -/
theorem component_end_tag_far {d : Nat} (hA : Answers S X) (hU : Letters S X)
    (x : OpenComponent S X D t Γ w c) (hl : Left S X (Quiet S X D t) t .tagged ((0, w) :: Γ) c)
    (y : EndTagAt S t w' g) (hne : w' ≠ w) (hd : d ∈ w') (hf : Farc d) (h3 : w'.head? ≠ some 33) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" := by
  obtain ⟨h1, h2⟩ := word_far hd hf h3
  exact component_end_tag_other hA hU x hl y hne h1 h2

/-- component.syntax.end-tag, when the component is the innermost open element and a block is open in
    its content (`L` is the block, and any open construct may be around it): no end tag closes the
    block. -/
theorem end_tag_in_block (hA : Answers S X) (hU : Letters S X) (hx : At S X D t L Γ j₀ p p) (hL : L.kind.isBlock = true)
    (hl : Left S X (Quiet S X D t) t L Γ p) (y : EndTagAt S t w' g) (h1 : isVoidWord w' = false)
    (h2 : autoWords.contains w' = false) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" := by
  rcases (end_tag_rejected hA hU hx hl y.lt y.slash (.inr (.inr hL))).end_code y |>.2 h1 with h | ⟨h, -⟩
  · exact h
  · rw [h2] at h; cases h

/-- **component.syntax.end-tag, component.syntax.no-implicit-close**, for the names of all elements, also
    `p`, `li` and the others that a start tag may close: where no start tag in the source text can
    have closed an element with the name of the end tag, the code is exactly
    `element_invalid_closing_tag`. So the end tag of an enclosing `p` or `li` does not close the
    component in `<p><Foo></p>`. -/
theorem component_end_tag_open (hA : Answers S X) (hU : Letters S X) (x : OpenComponent S X D t Γ w c)
    (hl : Left S X (Quiet S X D t) t .tagged ((0, w) :: Γ) c) (y : EndTagAt S t w' g) (hne : w' ≠ w)
    (h1 : isVoidWord w' = false) (h2 : ¬ ClosedByStart S X (cpsToString w')) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" := by
  rcases (component_end_tag hA hU x hl y hne).2 h1 with h | ⟨-, h, -⟩
  · exact h
  · exact absurd h h2

/-- `component_end_tag_open` with a block open in the component. -/
theorem end_tag_in_block_open (hA : Answers S X) (hU : Letters S X) (hx : At S X D t L Γ j₀ p p) (hL : L.kind.isBlock = true)
    (hl : Left S X (Quiet S X D t) t L Γ p) (y : EndTagAt S t w' g) (h1 : isVoidWord w' = false)
    (h2 : ¬ ClosedByStart S X (cpsToString w')) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "element_invalid_closing_tag" := by
  rcases (end_tag_rejected hA hU hx hl y.lt y.slash (.inr (.inr hL))).end_code y |>.2 h1 with h | ⟨-, h, -⟩
  · exact h
  · exact absurd h h2

/-- A malformed end tag in a component (markup.error.expected-token): `</` with no name, white space and
    `>` after it (`endText` is then `expected_token`, or `unexpected_eof` at the end of the source
    text) is rejected with that code, also when its name is that of the component. -/
theorem component_end_tag_malformed (hA : Answers S X) (hU : Letters S X) (x : OpenComponent S X D t Γ w c)
    (hl : Left S X (Quiet S X D t) t .tagged ((0, w) :: Γ) c) (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47)
    (h3 : S.size > t + 2) (h4 : S[skipWsFrom S S.size (t + 2 + (endName S t).length)]? ≠ some 62)
    (hE : Match grammar S X (.ref NT.EndTag) t ((0, w) :: Γ) none) :
    Rejected S X XTs D (.code "expected_token") (t + 1) := by
  obtain ⟨e, last, h5, h6, h8, h7⟩ := end_tag_rejected (XTs := XTs) hA hU (x.at_ hU).1 hl h1 h2 (.inl ⟨rfl, hE⟩)
  refine ⟨e, last, h5, h6, h8, ?_⟩
  rw [h7]
  have : cpAt S (skipWsFrom S S.size (t + 2 + (endName S t).length)) ≠ 62 := fun h => h4 ((cpAt_iff (by omega)).mp h)
  have ht : endText S t last = "expected_token" := by
    unfold endText
    simp only
    rw [ite_eq_right (by omega), ite_eq_left (by simpa using this)]
  exact congrArg _ ht

/-! ## component.syntax.no-implicit-close -/

/-- **component.syntax.no-implicit-close**: a component element ends in nothing but the `/>` of its
    start tag or its own end tag: whatever `ComponentElement` matches at `<` ends with `/>` or with an end
    tag that repeats its name, never before a start tag, the end tag of an element that encloses
    it, a tag of a block or the end of the source text. That the end tag of an enclosing element is
    then `element_invalid_closing_tag` is `component_end_tag` (and
    `component_end_tag_component`), which hold for every name `w'` other than that of the
    component. -/
theorem component_ends_itself {e : Nat} (hU : Letters S X)
    (h : Match grammar S X (.ref NT.ComponentElement) j Γ (some (e, Γ₁))) :
    ∃ n, Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) ∧
      ((∃ m, S[m]? = some 47 ∧ S[m + 1]? = some 62 ∧ e = m + 2) ∨
        ∃ t g, EndTagAt S t (slice S (j + 1) n) g ∧ e = g + 1) := by
  obtain ⟨-, n, m, hb, -, h⟩ := (component_iff hU).mp h
  refine ⟨n, hb.name.name Γ, ?_⟩
  rcases h with h | ⟨-, t, g, -, h⟩
  · exact .inl ⟨m, h⟩
  · exact .inr ⟨t, g, h⟩

/-- **component.syntax.no-implicit-close, "Conversely"**: the end tag of a component closes every regular
    element that is left open in its content: if the text between the start tag of the component and
    its end tag at `t` is whole items and then regular elements that are open at `t` (`Left`, nested to
    any depth, of any name whose end tag is not at `t`), then `ComponentElement`, and so `Node`,
    matches from `<` to the `>` of the end tag. -/
theorem component_closes (hA : Answers S X) (hU : Letters S X) (hb : Begin S X j n Γ)
    (hs : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) (some (a, (0, slice S (j + 1) n) :: Γ)))
    (hgt : S[a]? = some 62)
    (hl : Left S X (fun _ _ _ => True) t .tagged ((0, slice S (j + 1) n) :: Γ) (a + 1))
    (y : EndTagAt S t (slice S (j + 1) n) g) :
    Match grammar S X (.ref NT.ComponentElement) j Γ (some (g + 1, Γ)) ∧
      Match grammar S X (.ref NT.Node) j Γ (some (g + 1, Γ)) := by
  have x : AtEnd S X (fun _ => none) (t + 2) t (fun _ _ _ => True) (fun _ _ _ => True) false :=
    ⟨⟨fun _ _ _ _ _ => trivial⟩, by omega, y.lt, y.slash, fun _ _ _ _ _ => trivial, fun _ => ⟨trivial, by simp⟩,
      fun _ _ _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ => ⟨trivial, trivial⟩⟩
  have hst := (x.star_left hA hU (fun e i Γ r stk _ _ hm => ⟨hm, fun _ _ _ _ => trivial, by simp⟩) hl []
    ⟨by simp [Base], fun f hf => by cases hf⟩).run
  have h117 := (component_iff hU).mpr ⟨rfl, n, a, hb, hs, .inr ⟨hgt, t, g, .ref r15 hst, y, rfl⟩⟩
  exact ⟨h117, (node_iff hA hb).mpr h117⟩

/-! ## component.syntax.unclosed -/

/-- The text from `p` to `t` is whole nodes (sec-fragments): no element is open at `t` in it. -/
inductive Nodes (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (Γ : Env) : Nat → Prop
  | nil : Nodes S X D t Γ t
  | node {p p' : Nat} : Match grammar S X (.ref NT.Node) p Γ (some (p', Γ)) → Quiet S X D t (.ref NT.Node) p Γ →
      Nodes S X D t Γ p' → Nodes S X D t Γ p

/-- The text from `a` to `b` is whole nodes, as `Nodes`. -/
inductive NodesTo (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (Γ : Env) : Nat → Nat → Prop
  | nil {a : Nat} : NodesTo S X D t Γ a a
  | node {a a' b : Nat} : Match grammar S X (.ref NT.Node) a Γ (some (a', Γ)) → Quiet S X D t (.ref NT.Node) a Γ →
      NodesTo S X D t Γ a' b → NodesTo S X D t Γ a b

/-- **component.syntax.unclosed**: where the source text ends in the content of a component, after whole
    nodes, so that the component is the innermost open element, it is rejected with
    `block_unclosed`. -/
theorem component_unclosed (hA : Answers S X) (hU : Letters S X) (x : OpenComponent S X D S.size Γ w c)
    (hn : Nodes S X D S.size ((0, w) :: Γ) c) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "block_unclosed" := by
  have key : ∀ {p}, Nodes S X D S.size ((0, w) :: Γ) p → At S X D S.size .tagged ((0, w) :: Γ) c p p →
      At S X D S.size .tagged ((0, w) :: Γ) c S.size S.size := by
    intro p h
    induction h with
    | nil => exact id
    | node h1 h2 _ ih => exact fun hx => ih (.item hx h1 h2)
  exact unclosed_code hA (key hn (x.at_ hU).1)

/-- **component.syntax.unclosed**, with blocks open in the content: the component is still the innermost
    open element. The block tag at `p`, after whole nodes in the content of the component, opens the
    block `L`, whose content is whole nodes up to the end of the source text (`unclosed_block_code` holds
    for any constructs between them). -/
theorem component_unclosed_block {e : Expr} {p q : Nat} (hA : Answers S X) (hU : Letters S X)
    (x : OpenComponent S X D S.size Γ w c) (hn : NodesTo S X D S.size ((0, w) :: Γ) c p) (hb : BlockTag e L)
    (h1 : Match grammar S X e p ((0, w) :: Γ) (some (q, (0, w) :: Γ))) (h2 : Before S X D e p ((0, w) :: Γ) q)
    (hm : NodesTo S X D S.size ((0, w) :: Γ) q S.size) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "block_unclosed" := by
  have key : ∀ {L : Level} {j₀ a b : Nat}, L.iter = .ref NT.Node → NodesTo S X D S.size ((0, w) :: Γ) a b →
      At S X D S.size L ((0, w) :: Γ) j₀ a a → At S X D S.size L ((0, w) :: Γ) j₀ b b := by
    intro L j₀ a b hi h
    induction h with
    | nil => exact id
    | node h1 h2 _ ih => exact fun hx => ih (.item hx (hi ▸ h1) (hi ▸ h2))
  have hk : L.iter = .ref NT.Node ∧ L.kind.isBlock = true := by cases hb <;> exact ⟨rfl, rfl⟩
  exact unclosed_block_code hA (key hk.1 hm (.block (key rfl hn (x.at_ hU).1) trivial hb h1 h2)) hk.2

end SvelteSyntax.Pkg15Components01
