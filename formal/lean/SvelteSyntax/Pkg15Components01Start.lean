/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: a component element that does not match is
  rejected inside every open construct (component.syntax), and the codes of its start tag: a `/`
  that is not immediately followed by `>`, and the end of the source text.
-/
import SvelteSyntax.Pkg15Components01Element

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j j₀ k n m pm t b : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {L : Level} {XTs : Option Ext} {v : Verdict}

/-! ## The place of a component -/

/-- At a position with no `{` and no end tag, nothing that follows the content of the level is read
    (`Level.clauses`, `Level.close`). -/
theorem end_none {b : Nat} (hL : Low S X D pm P) (hb : S[b]? ≠ some 123) (hsz : b ≠ S.size) (hp : b < pm)
    (hs : ∀ (s : Stk) cs, cs.all nearc = true → J S X P T s (.lit (60 :: 47 :: cs) false) b Γ none false)
    (hsl : litAt S false [60, 47] b = false) (he : Enter S X L Γ b) (s₂ s₃ : Stk) :
    EndDead S X P T L s₂ s₃ b Γ false := by
  have no : ∀ {k : Nat} {e' : Expr} {s : Stk}, grammar.rules[k]? = some (.seq (.lit [123] false) e') →
      J S X P T s (.ref k) b Γ none false := fun hk => brace_no hk (hL.here hp) hb
  have hm : J S X P T s₃ (.ref 31) b Γ none false := mismatched_no hsl
  have hend : J S X P T s₃ (.ref 24) b Γ none false := .refN r24 (.seqNo (hs _ _ rfl))
  have w : ∀ {c : Expr}, L.clauses = none → L.close = some c →
      J S X P T s₃ c b Γ none false → EndDead S X P T L s₂ s₃ b Γ false := by
    intro c h1 h2 h3
    exact ⟨b, false, false, by rw [h1]; exact ⟨rfl, rfl⟩, by rw [h2]; exact h3, rfl⟩
  have w2 : ∀ {c c' : Expr}, L.clauses = some (.opt c') → L.close = some c →
      J S X P T s₂ c' b Γ none false → J S X P T s₃ c b Γ none false →
      EndDead S X P T L s₂ s₃ b Γ false := by
    intro c c' h1 h2 h3 h4
    exact ⟨b, false, false, by rw [h1]; exact .optNo h3, by rw [h2]; exact h4, rfl⟩
  cases L with
  | root => exact ⟨b, false, false, ⟨rfl, rfl⟩, ⟨hsz, rfl⟩, rfl⟩
  | options => exact w rfl rfl (.seqNo (hs _ _ (by decide)))
  | tagged => exact w rfl rfl hend
  | plain => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) hend hm)
  | fam n => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) hend
      (.choiceR (h₁ := false) (h₂ := false) (.andNo he) hm))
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

theorem Begin.no_end (x : Begin S X j n Γ) {cs : List Nat} : litAt S false (60 :: 47 :: cs) j = false := by
  cases hl : litAt S false (60 :: 47 :: cs) j with
  | false => rfl
  | true =>
    obtain ⟨c, hc, h, -⟩ := x.second
    have := (litAt_cons.mp (litAt_cons.mp hl).2).1
    rw [hc] at this; cases this; exact absurd rfl h

/-- No `script` or `style` element is read at a component (sec-component-syntax). -/
theorem Begin.raw (hL : Low S X D pm P) (x : Begin S X j n Γ) (hn : n ≤ pm) :
    J S X P T stk (.ref 9) j Γ none false ∧ J S X P T stk (.ref 13) j Γ none false := by
  have key : ∀ {k : Nat} {w : List Nat} {e : Expr}, grammar.rules[k]? = some (.seq (.lit (60 :: w) false)
      (.seq (.not (.ref 8)) e)) → plainWord w = true → w.all nearc = true → J S X P T stk (.ref k) j Γ none false := by
    intro k w e hk hw hw'
    have hc : (60 :: w).all nearc = true := by rw [List.all_cons, hw']; rfl
    refine .refN hk ?_
    cases hl : litAt S false (60 :: w) j with
    | false => exact .seqNo (x.lit_low hL hn hc hl)
    | true =>
      have h1 := x.lit_in hc hl
      have hp : ∃ p, Match grammar S X (.ref 8) (j + (60 :: w).length) Γ (some p) := by
        rcases nameEnd_cases (S := S) (X := X) (j + (60 :: w).length) Γ with ⟨hp, -⟩ | ⟨-, h⟩
        · rw [show j + (60 :: w).length = j + 1 + w.length by simp only [List.length_cons]; omega] at hp
          exact absurd ⟨(litAt_cons.mp hl).2, hp⟩ (x.name.not_word (Γ := Γ) hw)
        · exact h
      obtain ⟨p, hp⟩ := hp
      exact (J.seq (h₂ := false) (jlit hl) (.seqNo (.notNo hp (hL.not (by omega)) (by simp)))).flag (by simp)
  exact ⟨key r9 (by decide) (by decide), key r13 (by decide) (by decide)⟩

/-- **An item of every content can begin with a component** (sec-closed-by-start-tag: no component
    closes a regular element; sec-component-syntax): the condition `Enter` of an item holds. -/
theorem Begin.enter (x : Begin S X j n Γ) (L : Level) : Enter S X L Γ j := by
  cases L with
  | root =>
    suffices hs : Match grammar S X (.seq (.choice (.lit [115, 99, 114, 105, 112, 116] false)
        (.lit [115, 116, 121, 108, 101] false)) (.not (.ref 8))) (j + 1) Γ none from
      .ref r7 (.seqOk (lit1_run x.lt) hs)
    have key : ∀ {w : List Nat}, plainWord w = true → litAt S false w (j + 1) = true →
        ∃ p, Match grammar S X (.ref 8) (j + 1 + w.length) Γ (some p) := by
      intro w hw hl
      rcases nameEnd_cases (S := S) (X := X) (j + 1 + w.length) Γ with ⟨hp, -⟩ | ⟨-, h⟩
      · exact absurd ⟨hl, hp⟩ (x.name.not_word hw)
      · exact h
    rcases (picks_lit (S := S) (X := X) (i := j + 1) (Γ := Γ) [115, 116, 121, 108, 101]).choice
      [115, 99, 114, 105, 112, 116] with h | ⟨w, hw, hl, h⟩
    · exact .seqFail h
    · obtain ⟨p, hp⟩ := key ((by decide : ∀ w ∈ rawWords, plainWord w = true) w hw) hl
      exact .seqOk h (.not (r := some p) hp)
  | fam m =>
    have h1 : ∀ {ws : List (List Nat)} {e : Expr}, Picks S X (j + 1) Γ ws e → (∀ w ∈ ws, plainWord w = true) →
        Match grammar S X (.seq (.lit [60] false) (.seq e (.ref 23))) j Γ none := by
      intro ws e hx hw
      rcases hx.name with h | ⟨w, h1, h2, -⟩
      · exact .seqOk (lit1_run x.lt) h
      · exact absurd h2 (x.name.not_word (hw w h1))
    have h2 : ∀ {w v : List Nat}, plainWord w = true → plainWord v = true → Match grammar S X (.seq (.lit [60] false)
        (.seq (.choice (.lit w false) (.lit v false)) (.ref 23))) j Γ none :=
      fun hw hv => h1 ((picks_lit _).choice _) (by simp [hw, hv])
    match m with
    | 0 => exact .ref r34 (h1 (picks_lit _) (by decide))
    | 1 => exact .ref r35 (h2 (by decide) (by decide))
    | 2 => exact .ref r36 (h1 (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (picks_lit _))))))))))))))))))))))))))) (by decide))
    | 3 => exact .ref r37 (h2 (by decide) (by decide))
    | 4 => exact .ref r38 (h1 (picks_lit _) (by decide))
    | 5 => exact .ref r39 (h2 (by decide) (by decide))
    | 6 => exact .ref r40 (h2 (by decide) (by decide))
    | 7 => exact .ref r41 (h1 (picks_lit _) (by decide))
    | 8 => exact .ref r42 (h2 (by decide) (by decide))
    | 9 => exact .ref r43 (h1 (Picks.choice _ (Picks.choice _ (picks_lit _))) (by decide))
  | _ => trivial

/-- **A component at which no node matches is not read by any construct around it** (component.syntax):
    the open constructs around the component at `j` are those of `At`. -/
theorem Begin.place (hA : Answers S X) (hG : Good S X D t pm P) (x : Begin S X j n Γ) (hn : n ≤ pm) (hj : j ≤ t)
    (hx : At S X D t L Γ j₀ b j) (he : Enter S X L Γ b) (hd : NodeDead S X P T pm Γ j) : RootDead S X P T := by
  have hL := hG.low
  have hlt := x.name.lt
  obtain ⟨h1, h2, h3, h4⟩ := dead_of_at (P := P) (T := T) hA hG hx
  refine h4 (by omega) ?_
  rcases h2 with rfl | hop
  · have hs := x.lt
    have hsz : b ≠ S.size := by have := (Array.getElem?_eq_some_iff.mp hs).1; omega
    intro s₁ s₂ s₃ c1 c2 c3
    have h16 := (hd _ (c1.around j₀)).1
    have hd' := hd.tail (L := L) _ (c1.around j₀)
    refine ⟨b, true, false, .starEnd ?_, end_none hL (by rw [hs]; simp) hsz (by omega)
      (fun s cs hc => x.lit_low hL hn (by rw [List.all_cons, List.all_cons, hc]; rfl) x.no_end) x.no_end he s₂ s₃, rfl⟩
    cases L with
    | root =>
      obtain ⟨h9, h13⟩ := x.raw (T := T) (stk := (Level.root.content, j₀) :: s₁) hL hn
      exact (J.choiceR (h₁ := false) (h₂ := true) h9 (.choiceR (h₁ := false) (h₂ := true) h13
        (.seq (h₁ := false) (h₂ := true) (.notOk he) h16))).flag (by simp)
    | fam n =>
      obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd'
      exact (J.seq (.notOk he) (.seq h4 h5)).flag (by simpa using h6)
    | _ => exact h16
  · exact level_of_tail hL (hop.mono (by have := hG.le; omega)) he (h3 hj hd.tail)

/-- A component element does not match when what follows its name does not (component.syntax). -/
theorem Begin.dead (hL : Low S X D pm P) (x : Begin S X j n Γ) (hn : n ≤ pm)
    (hb : ∀ stk, Around pm stk → Ctx pm .element ((117, j) :: stk) → J S X P T ((117, j) :: stk) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
      (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref 15) (.ref 24)))))) (j + 1) Γ none true) :
    NodeDead S X P T pm Γ j := by
  intro stk hs
  have hj : j < pm := by have := x.name.lt; omega
  obtain ⟨k, hk⟩ := x.comp
  have hsn := hs.node hj
  refine ⟨x.node hL hn hs (.refN r117 ((J.seq (jlit1 x.lt) (.seq (.andYes hk)
    (hb _ hsn (hsn.element rfl rfl rfl rfl hj)))).flag (h₁ := true) (by simp))), (x.others hL hn hs).2.2.2⟩

/-! ## Rejection -/

/-- **A component name that begins no component element is rejected** (component.syntax): for every
    source text and every open construct around `j`, if `<` and the name of a component are at
    `j` and `ComponentElement` does not match there (so by `component_iff` its start tag is
    followed neither by `/>` nor by `>`, a fragment and a matching end tag), the source text is
    rejected. -/
theorem component_rejected (hA : Answers S X) (hU : Letters S X)
    (hx : At S X D t L Γ j₀ b j) (he : Enter S X L Γ b) (hj : j ≤ t) (hlt : S[j]? = some 60)
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (k, Γ₁)))
    (hno : ∀ e, ¬ Match grammar S X (.ref NT.ComponentElement) j Γ (some (e, Γ))) :
    ∃ e, syntaxErrorCmp S X XTs D = some e := by
  obtain ⟨rfl, -⟩ := ref_some r29 hc
  obtain ⟨n, hnm⟩ := compName_of hU hc
  have x : Begin S X j n Γ₁ := ⟨hlt, ⟨k, hc⟩, hnm⟩
  have hjs : j ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp hlt).1; omega
  have h117 : Match grammar S X (.ref 117) j Γ₁ none := by
    obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := 117)
      (Array.getElem?_eq_some_iff.mp r117).1 hjs Γ₁
    cases r with
    | none => exact hr
    | some p =>
      obtain ⟨p1, p2⟩ := p
      obtain ⟨rfl, -⟩ := ref_some r117 hr
      exact absurd hr (hno p1)
  have h16 := (node_iff hA x).mpr h117
  -- every failure is allowed, and `Text` has one at `<`
  have hG : Good S X D t (t + n + 1) (fun _ _ _ => True) := ⟨⟨fun _ _ _ _ _ => trivial⟩, by omega, fun h => by omega⟩
  have hnd : NodeDead S X (fun _ _ _ => True) (fun _ _ _ => True) (t + n + 1) Γ₁ j := by
    intro stk hs
    refine ⟨⟨h16, fun _ _ _ _ => trivial, fun _ => ?_⟩, (x.others hG.low (by omega) hs).2.2.2⟩
    have hd : clsStep S true [(60, 60), (123, 123)] j = none := by simp [clsStep, hlt, inRanges]
    exact ⟨[(17, j), (16, j)] ++ stk, j, .cls, ⟨[(17, j), (16, j)], _, j, Γ₁, rfl,
      .call (s := [(17, j)]) r16 (.choiceL (.call (s := []) r17 (.plus (.seqL .here)))), .cls hd⟩, trivial⟩
  obtain ⟨e, he, hJ⟩ := x.place hA hG (by omega) hj hx he hnd
  cases hs : syntaxErrorCmp S X XTs D with
  | some e => exact ⟨e, rfl⟩
  | none =>
    obtain ⟨Γ', hm⟩ := (syntaxErrorCmp_none_iff S X XTs D hA.sound).mp hs
    cases hJ.run.det hm
    exact absurd rfl he

/-! ## The codes of a start tag -/

/-- The failures inside a start tag are allowed for every verdict (sec-start-tags). -/
theorem start_J (hA : Answers S X) (hn : n ≤ S.size) (hs : Base pm stk) (hm : Match grammar S X (.ref 55) n Γ r)
    (hp : ∀ fs p ex, Fails S X (.ref 55) n Γ [] fs p ex → p ≤ pm) :
    J S X (Allowed S X D pm v) T stk (.ref 55) n Γ r false := by
  refine ⟨hm, fun fs p ex h => ?_, by simp⟩
  obtain ⟨-, h1, h2⟩ := startTag_fails (D := D) hA hn h
  obtain ⟨s, rfl, h3⟩ := fails_base hs.style h
  have := hp _ _ _ h3
  refine ⟨?_, h2⟩
  by_cases hlt : p < pm
  · exact .inl hlt
  · exact .inr (.inl ⟨by omega, h1⟩)

theorem allowed_name (hn : n ≤ pm) (hj : j < n) : Allowed S X D pm v ((22, j) :: stk) n .cls := by
  refine ⟨?_, declOk_of fun _ h => by cases h⟩
  by_cases h : n < pm
  · exact .inl h
  · refine .inr (.inl ⟨by omega, ?_⟩)
    rw [verdict_head rfl]
    have : (j == n) = false := by simp; omega
    simp [headVerdict, this, NT.EndTag, NT.ElementName]

theorem litK_eq (hs : Base pm stk) (cs : List Nat) : litK S stk cs false i = litFailAt S cs false i := by
  unfold litK; rw [hs.style]; rfl

/-- A failure of `/>` or `>` after a start tag (sec-component-elements-syntax). -/
theorem verdict_comp {ex : Expected} {p : Nat} (hj : j < p) : verdict S p ⟨ex, (117, j) :: stk⟩ =
    if ex == .lit [47, 62] 1 then some (.code "expected_token")
    else if (ex == .lit [47, 62] 0 || ex == .lit [62] 0) && decide (S.size ≤ p) then some (.code "unexpected_eof")
    else none := by
  rw [verdict_head rfl]
  simp only [headVerdict, hj, NT.EndTag, NT.ElementName, NT.ComponentElement, decide_true]
  rfl

/-- **A `/` that is not immediately followed by `>`** (component.syntax: the `/` of a self-closing tag
    MUST be immediately followed by `>`): for every source text and every open construct around
    `j`, if the start tag of a component stops at a `/` at `k` and the next code point is not `>`,
    or the source text ends there, the source text is rejected with `expected_token`
    (markup.error.expected-token). The start tag does not stop being matchable after the `/`
    (`hq`): no path of Match in it fails after `k + 1`. -/
theorem slash_code (hA : Answers S X) (hU : Letters S X)
    (hx : At S X D k L Γ j₀ b j) (he : Enter S X L Γ b) (hlt : S[j]? = some 60)
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (m, Γ₁)))
    (hn : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)))
    (hs : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) (some (k, (0, slice S (j + 1) n) :: Γ)))
    (hq : ∀ fs p ex, Fails S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) [] fs p ex → p ≤ k + 1)
    (h1 : S[k]? = some 47) (h2 : S[k + 1]? ≠ some 62) : Rejected S X XTs D (.code "expected_token") (k + 1) := by
  have x := begin_of hU hlt hc hn
  have hjn := x.name.lt
  have hnk := Match.le hA.sound hs rfl
  have hG : Good S X D k (k + 1) (Allowed S X D (k + 1) (.code "expected_token")) :=
    ⟨allowed_low, by omega, fun h => by omega⟩
  refine code_of_root hA (x.place hA hG (by omega) (by omega) hx he (x.dead hG.low (by omega) ?_))
  intro stk hs' hC
  have hl : litAt S false [47, 62] k = false := by
    cases hl : litAt S false [47, 62] k with
    | false => rfl
    | true => exact absurd (litAt_cons.mp (litAt_cons.mp hl).2).1 h2
  have hk : litFailAt S [47, 62] false k = 1 := by
    obtain ⟨h3, -, h5⟩ := litFailAt_first (litStep_none hl)
    cases h : litFailAt S [47, 62] false k with
    | zero =>
      rw [h] at h5
      simp only [List.take_succ_cons, List.take_zero] at h5
      rw [litAt_cons.mpr ⟨h1, rfl⟩] at h5; cases h5
    | succ m => rw [h] at h3; simp only [List.length_cons, List.length_nil] at h3; omega
  have hv : verdict S (k + 1) ⟨.lit [47, 62] 1, (117, j) :: stk⟩ = some (.code "expected_token") := by
    rw [verdict_comp (by omega)]; rfl
  refine (J.seq (h₁ := false) (h₂ := true) (x.name.name Γ |> fun h => ((jname h).2.1 _ (allowed_name (by omega) hjn)).capture)
    ((J.seq (h₁ := false) (h₂ := true) (start_J hA x.le_size hC.base hs hq) ?_).flag (by simp))).flag (by simp)
  refine (J.choiceR (h₁ := true) (h₂ := false) (.litNo (litStep_none hl) ?_ ?_) (.seqNo
    (jlitHead hG.low (by rw [h1]; simp) (by omega)))).flag (by simp)
  · rw [litK_eq hC.base, hk]
    exact ⟨.inr (.inr ⟨Nat.le_refl _, hv⟩), declOk_of fun _ h => by cases h⟩
  · intro _
    rw [litK_eq hC.base, hk]
    exact ⟨Nat.le_refl _, hv⟩

/-- component.syntax: a `/` in the start tag of a component at the end of the source text is not
    immediately followed by `>`: `expected_token`, with no assumption on the start tag. -/
theorem slash_eof_code (hA : Answers S X) (hU : Letters S X)
    (hx : At S X D k L Γ j₀ b j) (he : Enter S X L Γ b) (hlt : S[j]? = some 60)
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (m, Γ₁)))
    (hn : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)))
    (hs : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) (some (k, (0, slice S (j + 1) n) :: Γ)))
    (h1 : S[k]? = some 47) (h2 : k + 1 = S.size) : Rejected S X XTs D (.code "expected_token") (k + 1) :=
  slash_code hA hU hx he hlt hc hn hs
    (fun _ _ _ h => h2 ▸ (startTag_fails (D := D) hA (begin_of hU hlt hc hn).le_size h).1) h1 (by rw [h2]; simp)

/-- **A start tag cut off by the end of the source text** (component.syntax): for every source text and
    every open construct around `j`, if the start tag of a component, that is its name and its
    attributes, ends at the end of the source text, the source text is rejected with
    `unexpected_eof`. -/
theorem start_eof_code (hA : Answers S X) (hU : Letters S X)
    (hx : At S X D S.size L Γ j₀ b j) (he : Enter S X L Γ b) (hlt : S[j]? = some 60)
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (m, Γ₁)))
    (hn : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)))
    (hs : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
      (some (S.size, (0, slice S (j + 1) n) :: Γ))) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "unexpected_eof" := by
  have x := begin_of hU hlt hc hn
  have hjn := x.name.lt
  have hns := x.le_size
  have hG : Good S X D S.size S.size (Allowed S X D S.size (.code "unexpected_eof")) :=
    ⟨allowed_low, Nat.le_refl _, fun _ => ⟨rfl, fun b ex stk hb hd _ => ⟨.inr (.inl ⟨rfl, verdict_text hb⟩), hd⟩⟩⟩
  refine Rejected.code (pm := S.size) (v := .code "unexpected_eof") ?_ (fun _ => rfl) (by decide) (by decide)
  refine code_of_root hA (x.place hA hG (by omega) (by omega) hx he (x.dead hG.low (by omega) ?_))
  intro stk hs' hC
  have hend : S[S.size]? = none := by simp
  have hv : ∀ {cs}, cs = [47, 62] ∨ cs = [62] → verdict S S.size ⟨.lit cs 0, (117, j) :: stk⟩ = some (.code "unexpected_eof") := by
    intro cs h
    rw [verdict_comp (by omega)]
    simp only [Nat.le_refl, decide_true]
    rcases h with rfl | rfl <;> rfl
  have hl : ∀ {c cs}, c :: cs = [47, 62] ∨ c :: cs = [62] →
      J S X (Allowed S X D S.size (.code "unexpected_eof")) (Gives S S.size (.code "unexpected_eof"))
        ((117, j) :: stk) (.lit (c :: cs) false) S.size ((0, slice S (j + 1) n) :: Γ) none true := by
    intro c cs h
    have hne : S[S.size]? ≠ some c := by rw [hend]; simp
    refine .litNo (litStep_none (litAt_head hne)) ?_ (fun _ => ?_)
    · rw [litK_zero hne]
      exact ⟨.inr (.inr ⟨Nat.le_refl _, hv h⟩), declOk_of fun _ h => by cases h⟩
    · rw [litK_zero hne]; exact ⟨Nat.le_refl _, hv h⟩
  exact (J.seq (h₁ := false) (h₂ := true) (x.name.name Γ |> fun h => ((jname h).2.1 _ (allowed_name (by omega) hjn)).capture)
    ((J.seq (h₁ := false) (h₂ := true) (start_J hA x.le_size hC.base hs
      (fun fs p ex h => (startTag_fails (D := D) hA hns h).1)) (J.choiceR (hl (.inl rfl)) (.seqNo (hl (.inr rfl))))).flag
        (by simp))).flag (by simp)

/-! ## The end of the source text in the content -/

theorem verdict_here {s : Stk} {p : Nat} {ex : Expected} {f : Nat × Nat} (hf : readNTs.contains f.1 = false)
    (hs : ∀ g ∈ s, g.2 = p) (hp : S.size ≤ p) :
    verdict S p ⟨ex, s ++ f :: stk⟩ = none ∨ verdict S p ⟨ex, s ++ f :: stk⟩ = some (.code "block_unclosed") := by
  have hn : S[p]? = none := Array.getElem?_eq_none_iff.mpr hp
  have key : ∀ (g : Nat × Nat) (r : Stk), g.2 = p → headVerdict S p ex g r = none ∨
      headVerdict S p ex g r = some (.code "block_unclosed") := by
    intro g r hg
    unfold headVerdict
    rw [hg, hn]
    split
    · rw [ite_eq_right (by omega)]
      split
      · exact .inr rfl
      · exact .inl rfl
    · split
      · left; simp
      · split
        · rename_i h; simp at h
        · split
          · exact .inr rfl
          · exact .inl rfl
  have hf' : ∀ r, headVerdict S p ex f r = none := by
    intro r
    simp only [readNTs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hf
    simp [headVerdict, hf]
  cases s with
  | nil => exact .inl (verdict_other hf)
  | cons g s =>
    unfold verdict
    simp only [List.cons_append, dropWs]
    split
    · rename_i g' s' he
      split at he
      · cases s with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          rw [← he.1]; exact .inl (hf' _)
        | cons g'' s =>
          simp only [List.cons_append, List.cons.injEq] at he
          rw [← he.1]; exact key _ _ (hs _ (by simp))
      · simp only [List.cons.injEq] at he
        rw [← he.1]; exact key _ _ (hs _ (by simp))
    · exact .inl rfl

/-- **The end of the source text while a component is the innermost open element**
    (component.syntax.unclosed): the innermost open construct at the end of the source text is a
    component (or a special element, whose production is the same after the name). -/
theorem unclosed_code (hA : Answers S X) (hx : At S X D S.size .tagged Γ j₀ S.size S.size) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "block_unclosed" := by
  have hG : Good S X D S.size S.size (Allowed S X D S.size (.code "block_unclosed")) :=
    ⟨allowed_low, Nat.le_refl _, fun _ => ⟨rfl, fun b ex stk hb hd _ => ⟨.inr (.inl ⟨rfl, verdict_text hb⟩), hd⟩⟩⟩
  refine Rejected.code (pm := S.size) (v := .code "block_unclosed") ?_ (fun _ => rfl) (by decide) (by decide)
  refine code_of_level hA hx (Nat.le_refl _) hG ?_
  have hend : ∀ c, S[S.size]? ≠ some c := by simp
  intro s₁ s₂ s₃ h1 h2 h3
  have hh : Here S X D (Allowed S X D S.size (.code "block_unclosed")) ((15, j₀) :: s₁) S.size := by
    intro s ex hs hd
    refine ⟨?_, hd⟩
    rcases verdict_here (S := S) (stk := s₁) (ex := ex) (f := (15, j₀)) rfl hs (Nat.le_refl _) with h | h
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr ⟨Nat.le_refl _, h⟩)
  have hv : verdict S S.size ⟨.lit [60, 47] 0, (24, S.size) :: s₃⟩ = some (.code "block_unclosed") := by
    rw [verdict_head rfl]
    simp [headVerdict, h3.kind, Level.kind, NT.EndTag]
  refine ⟨S.size, false, true, .starEnd ?_, ⟨S.size, false, true, ⟨rfl, rfl⟩, .refN r24 (.seqNo ?_), rfl⟩, rfl⟩
  · exact .refN r16 (.choiceR (h₁ := false) (h₂ := false) (text_no hh.push (fun c hc => absurd hc (hend c)))
      (.choiceR (h₁ := false) (h₂ := false) (comment_no hh.push (hend _))
        (.choiceR (h₁ := false) (h₂ := false) (element_no hh.push (hend _)) (braces_no hh.push (hend _)))))
  · refine .litNo (litStep_none (litAt_head (hend _))) ?_ (fun _ => ?_)
    · rw [litK_zero (hend _)]
      exact ⟨.inr (.inr ⟨Nat.le_refl _, hv⟩), declOk_of fun _ h => by cases h⟩
    · rw [litK_zero (hend _)]; exact ⟨Nat.le_refl _, hv⟩

/-- **The end of the source text in a block in the content of a component** (component.syntax.unclosed,
    block.unclosed): the innermost open construct is a block `L`, inside any open constructs (`At`),
    so a component around it is still the innermost open element when no regular element is
    between them; the code is `block_unclosed`. -/
theorem unclosed_block_code (hA : Answers S X) (hx : At S X D S.size L Γ j₀ S.size S.size) (hL : L.kind.isBlock = true) :
    (syntaxErrorCmp S X XTs D).map (·.code) = some "block_unclosed" := by
  have hG : Good S X D S.size S.size (Allowed S X D S.size (.code "block_unclosed")) :=
    ⟨allowed_low, Nat.le_refl _, fun _ => ⟨rfl, fun b ex stk hb hd _ => ⟨.inr (.inl ⟨rfl, verdict_text hb⟩), hd⟩⟩⟩
  refine Rejected.code (pm := S.size) (v := .code "block_unclosed") ?_ (fun _ => rfl) (by decide) (by decide)
  refine code_of_level hA hx (Nat.le_refl _) hG ?_
  have hend : ∀ c, S[S.size]? ≠ some c := by simp
  intro s₁ s₂ s₃ h1 h2 h3
  have hh : Here S X D (Allowed S X D S.size (.code "block_unclosed")) ((15, j₀) :: s₁) S.size := by
    intro s ex hs hd
    refine ⟨?_, hd⟩
    rcases verdict_here (S := S) (stk := s₁) (ex := ex) (f := (15, j₀)) rfl hs (Nat.le_refl _) with h | h
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr ⟨Nat.le_refl _, h⟩)
  have hv : verdict S S.size ⟨.cls, (17, S.size) :: (16, S.size) :: (15, j₀) :: s₁⟩ = some (.code "block_unclosed") := by
    have hk : kindOf ((16, S.size) :: (15, j₀) :: s₁) = L.kind := (kindOf_push rfl).trans ((kindOf_push rfl).trans h1.kind)
    rw [verdict_head rfl]
    simp [headVerdict, hk, hL, NT.EndTag, NT.ElementName, NT.ComponentElement]
  have hs : J S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed"))
      ((15, j₀) :: s₁) (.star (.ref 16)) S.size Γ (some (S.size, Γ)) true := by
    refine .starEnd (.refN r16 ((J.choiceR (h₁ := true) (h₂ := false) (.refN r17 (.plus (.seqNo (.clsNo ?_ ?_ ?_))))
      (.choiceR (h₁ := false) (h₂ := false) (comment_no hh.push (hend _))
        (.choiceR (h₁ := false) (h₂ := false) (element_no hh.push (hend _)) (braces_no hh.push (hend _))))).flag (by simp)))
    · simp [clsStep]
    · exact ⟨.inr (.inr ⟨Nat.le_refl _, hv⟩), declOk_of fun _ h => by cases h⟩
    · exact fun _ => ⟨Nat.le_refl _, hv⟩
  have no : ∀ {k : Nat} {e' : Expr} {s : Stk}, readNTs.contains k = false → grammar.rules[k]? = some (.seq (.lit [123] false) e') →
      J S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed")) s (.ref k) S.size Γ none false :=
    fun hk hr => .refN hr (.seqNo (.litNo (litStep_none (litAt_head (hend _)))
      ⟨.inr (.inl ⟨by rw [litK_zero (hend _)]; rfl, verdict_other hk⟩), declOk_of fun _ h => by cases h⟩ (by simp)))
  have w : ∀ {c : Expr}, L.clauses = none → L.close = some c →
      J S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed")) s₃ c S.size Γ none false →
      EndDead S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed")) L s₂ s₃ S.size Γ false := by
    intro c h1 h2 h3
    exact ⟨S.size, false, false, by rw [h1]; exact ⟨rfl, rfl⟩, by rw [h2]; exact h3, rfl⟩
  have w2 : ∀ {c c' : Expr}, L.clauses = some (.opt c') → L.close = some c →
      J S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed")) s₂ c' S.size Γ none false →
      J S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed")) s₃ c S.size Γ none false →
      EndDead S X (Allowed S X D S.size (.code "block_unclosed")) (Gives S S.size (.code "block_unclosed")) L s₂ s₃ S.size Γ false := by
    intro c c' h1 h2 h3 h4
    exact ⟨S.size, false, false, by rw [h1]; exact .optNo h3, by rw [h2]; exact h4, rfl⟩
  cases L with
  | root => cases hL
  | options => cases hL
  | tagged => cases hL
  | plain => cases hL
  | fam m => cases hL
  | ifMain => exact ⟨S.size, true, false, hs, w2 rfl rfl (.refN r67 (.choiceR (h₁ := false) (h₂ := false) (no rfl r68) (no rfl r69))) (no rfl r70), rfl⟩
  | ifElse => exact ⟨S.size, true, false, hs, w rfl rfl (no rfl r70), rfl⟩
  | eachMain => exact ⟨S.size, true, false, hs, w2 rfl rfl (no rfl r75) (no rfl r76), rfl⟩
  | eachElse => exact ⟨S.size, true, false, hs, w rfl rfl (no rfl r76), rfl⟩
  | key => exact ⟨S.size, true, false, hs, w rfl rfl (no rfl r78), rfl⟩
  | snippet => exact ⟨S.size, true, false, hs, w rfl rfl (no rfl r88), rfl⟩
  | awaitBoth => exact ⟨S.size, true, false, hs, w2 rfl rfl (.choiceR (h₁ := false) (h₂ := false) (.seqNo (no rfl r82)) (.seqNo (no rfl r83))) (no rfl r85), rfl⟩
  | awaitThen => exact ⟨S.size, true, false, hs, w2 rfl rfl (no rfl r82) (no rfl r85), rfl⟩
  | awaitCatch => exact ⟨S.size, true, false, hs, w2 rfl rfl (no rfl r83) (no rfl r85), rfl⟩
  | awaitDone => exact ⟨S.size, true, false, hs, w rfl rfl (no rfl r85), rfl⟩

end SvelteSyntax.Pkg15Components01
