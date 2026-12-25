/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: a script whose content the parser rejects
  (sec-externalprogram step 2). `script_code`: where a `script` element begins at the top level of the component, an end
  tag follows and `@Program` fails at the end of the start tag, the source text is rejected with `js_parse_error`, whatever
  follows, and without a hypothesis on other errors: the content is where the source text stops being matchable.
-/
import SvelteSyntax.Pkg00Front06Externals
import SvelteSyntax.Pkg15Components01Reach

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg00Front04 (firstCode classifyNote classifyNote_eq failPos_run)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {t c b j k e pm j₀ : Nat} {Γ : Env} {h ts : Bool} {L : Level}

/-- The start tag of a `script` element (sec-script-element). -/
def scriptStart : Expr :=
  seqTo [.lit [60, 115, 99, 114, 105, 112, 116] false, .not (.ref 8), .ref 0, .star (.seq (.ref 10) (.ref 0))] (.lit [62] false)

/-- **A script begins at `t`, with its content at `c`** (sec-script-element): `t` is a position at the top level of the component at
    which an item begins (`At`, sec-blocks-syntax-errors), and its start tag is read from `t` to `c`. -/
def ScriptAt (S : Array Nat) (X : Ext) (D : DeclOracle) (t c : Nat) : Prop :=
  ∃ Γ j₀, At S X D t .root Γ j₀ t t ∧ Match grammar S X scriptStart t Γ (some (c, Γ)) ∧ Before S X D scriptStart t Γ c

/-- At the root, the items before `t` are read, so that what follows them decides. -/
theorem root_run (hA : Answers S X) (hG : Good S X D t pm P) {r : Nat} (x : At S X D t L Γ j₀ b j) : L = .root → b ≤ t →
    J S X P T [(6, 0)] (.star Level.root.iter) b Γ (some (r, Γ)) h →
    Γ = [] ∧ J S X P T [(6, 0)] (.star Level.root.iter) 0 [] (some (r, [])) h := by
  induction x with
  | root => exact fun _ _ hj => ⟨rfl, hj⟩
  | @item L Γ j₀ b b' _ hm hq ih =>
    rintro rfl ht hj
    have hbb := Match.le hA.sound hm rfl
    have hs : Around pm [(6, 0)] := by
      have hc : Ctx pm Level.root.kind [] := ⟨by simp [Base], rfl, fun _ f hf => by cases hf⟩
      exact hc.around 0
    exact ih rfl (by omega) ((J.starNext (quiet_J hG hs hm hq) hj).flag (by simp))
  | omitted => rintro ⟨⟩
  | block _ _ hb => rintro rfl; cases hb
  | clause _ hc => rintro rfl; cases hc
  | element _ _ _ _ hk => rintro rfl; cases hk
  | options => rintro ⟨⟩

/-- The parts of a start tag. -/
theorem scriptStart_parts (hA : Answers S X) (h : Match grammar S X scriptStart t Γ (some (c, Γ))) :
    litAt S false [60, 115, 99, 114, 105, 112, 116] t = true ∧ Match grammar S X (.ref 8) (t + 7) Γ none ∧
      t + 7 < c ∧ S[c - 1]? = some 62 := by
  obtain ⟨j1, Γ1, h1, x1⟩ := seq_some h
  obtain ⟨hl, rfl, rfl⟩ := lit_some h1
  obtain ⟨j2, Γ2, h2, x2⟩ := seq_some x1
  have h8 : Match grammar S X (.ref 8) (t + 7) Γ1 none ∧ j2 = t + 7 := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at h2
    generalize hr : some (j2, Γ2) = r at h2
    cases h2 with
    | @not _ _ _ r' hm => cases r' with
      | none => simp at hr; exact ⟨hm, hr.1⟩
      | some p => simp at hr
  obtain ⟨h8, rfl⟩ := h8
  obtain ⟨j3, Γ3, h3, x3⟩ := seq_some x2
  obtain ⟨j4, Γ4, h4, x4⟩ := seq_some x3
  obtain ⟨h5, rfl, -⟩ := lit1_some x4
  have := Match.le hA.sound h3 rfl
  have := Match.le hA.sound h4 rfl
  exact ⟨hl, h8, by omega, by simpa using h5⟩

/-- The failures of a piece that the recording run reads: none is at `q` or after it. -/
theorem piece_run {e : Expr} {i q fu : Nat} (hA : Answers S X) (hi : i ≤ S.size)
    (hd : ∀ d, d ≤ S.size → Int.declFailCodeInt S X D d = none)
    (h : (traceL grammar S X fu e i (Γ, none) [] false {}).1.isSome = true ∧
      (traceL grammar S X fu e i (Γ, none) [] false {}).2.pos < q) : Before S X D e i Γ q := by
  intro fs p ex hf
  refine ⟨?_, ?_⟩
  · rcases ht : traceL grammar S X fu e i (Γ, none) [] false {} with ⟨r, f⟩
    rw [ht] at h
    cases r with
    | none => cases h.1
    | some r =>
      have := (traceL_step _ _ _ _ _ _ _ _ ht (fun _ => rfl)).2.2.1 _ _ _ hf
      have h2 := h.2
      simp only at h2
      rcases this with h | ⟨h, -⟩ <;> omega
  · intro d hx
    subst hx
    obtain ⟨s, a, q, Δ, rfl, hc, ht⟩ := hf
    have hb := Pkg15Components01.Chain.bound hA.sound hc hi
    cases ht with
    | ext _ => exact hd d (by omega)

/-- `<script>`. -/
def scriptOpen : List Nat := [60, 115, 99, 114, 105, 112, 116, 62]

/-- A source text that begins with `<script>`: `ScriptAt` holds, whatever follows. -/
theorem script_at_start (hl : litAt S false scriptOpen 0 = true) : ScriptAt S X D 0 8 := by
  suffices H : ∀ P : FailProp, Low S X D 8 P →
      J S X P (fun _ _ _ => True) [] scriptStart 0 [] (some (8, [])) false by
    have hJ := H (fun _ p ex => p < 8 ∧ DeclOk S X D ex) ⟨fun _ _ _ h hd => ⟨h, hd⟩⟩
    exact ⟨[], 0, .root, hJ.run, fun _ _ _ h => hJ.all _ _ _ h⟩
  intro P hL
  obtain ⟨h1, h2⟩ := (lit_append (u := [60, 115, 99, 114, 105, 112, 116]) (v := [62])).mp hl
  have h62 : S[7]? = some 62 := (litAt_cons.mp h2).1
  have hw : WsRun S 7 7 := ⟨Nat.le_refl _, fun _ h1 h2 => by omega, by
    rintro ⟨d, hd, hd'⟩; rw [h62] at hd; cases hd; exact absurd (isWs_iff.mpr hd') (by decide)⟩
  have hc : ∀ (rs : List (Nat × Nat)) (Γ : Env) (neg : Bool), clsStep S neg rs 7 = none →
      Match grammar S X (.cls neg rs) 7 Γ none := by
    intro rs Γ neg h
    have := Match.cls (g := grammar) (S := S) (X := X) (neg := neg) (rs := rs) (i := 7) (Γ := Γ)
    rwa [h] at this
  have h8 : Match grammar S X (.ref 8) 7 [] none := by
    refine .ref (r := none) r8 (hc _ _ _ ?_)
    unfold clsStep; rw [h62]; decide
  have x10 : J S X P (fun _ _ _ => True) [] (.ref 10) 7 [] none false := by
    refine .refN r10 (.seqNo (.refN r11 (.plus (.seqNo (.clsNo ?_ (hL.cls (by omega)) (by simp))))))
    unfold clsStep; rw [h62]; decide
  exact (J.seq (h₁ := false) (h₂ := false) (jlit h1) (.seq (h₁ := false) (h₂ := false) (.notOk h8)
      (.seq (h₁ := false) (h₂ := false) (jws hw (hL.cls (by omega)) (by simp))
        (.seq (h₁ := false) (h₂ := false) (.starEnd (.seqNo x10)) (jlit1 h62))))).flag (by simp)

/-- `ScriptAt`, computed by the run that records the failures (`traceL`): `t` is a position at the top level (`At`), the start tag is read up to `c`,
    no path in it fails at `c` or after it, and no declaration is rejected in the source text. It gives `ScriptAt` for a start tag with
    attributes and for a script after other items. -/
theorem script_at_run {fu : Nat} (hA : Answers S X) (hat : At S X D t .root Γ j₀ t t) (ht : t ≤ S.size)
    (hd : ∀ d, d ≤ S.size → Int.declFailCodeInt S X D d = none)
    (hm : ((interp grammar S X fu scriptStart t Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (c, Γ)))
    (h : (traceL grammar S X fu scriptStart t (Γ, none) [] false {}).1.isSome = true ∧
      (traceL grammar S X fu scriptStart t (Γ, none) [] false {}).2.pos < c) : ScriptAt S X D t c := by
  refine ⟨Γ, j₀, hat, ?_, piece_run hA ht hd h⟩
  cases hi : interp grammar S X fu scriptStart t Γ with
  | none => rw [hi] at hm; cases hm
  | some r' =>
    rw [hi] at hm
    cases r' with
    | none => cases hm
    | some p => obtain ⟨a, b, c⟩ := p; cases hm; exact interp_sound_match hi

/-- What fails where the parser reads the first token of a script. -/
def ScriptFail (t c : Nat) : FailProp := fun fs _ ex => ex = .ext .program c ∧ fs = [(9, t), (6, 0)]

/-- **notation.syntax-error.js-parse-error** for the content of a script: where a script begins at `t`, its end tag
    `</script` follows the content that begins at `c`, and `@Program` fails there, the code is `js_parse_error`. -/
theorem script_code (hA : Answers S X) (hs : ScriptAt S X D t c) (hx : X .program c = none) (hk : c ≤ k)
    (he : hasAt S k "</script" = true) (hk' : S[k]? = some 60) : firstCode S X ts D = some "js_parse_error" := by
  obtain ⟨Γ, j₀, hat, hm, hB⟩ := hs
  obtain ⟨hl, h8, hc, hgt⟩ := scriptStart_parts hA hm
  have hks := (Array.getElem?_eq_some_iff.mp hk').1
  obtain ⟨pm, hw⟩ : ∃ pm, WsRun S c pm := ⟨_, Pkg10TemplateTags01.skipWs_run S S.size c (by omega)⟩
  have hpos : extFailPos S c = pm := failPos_run rfl hw
  have hpk : pm ≤ k := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨d, hd, hd'⟩ := hw.2.1 k hk (by omega)
    rw [hk'] at hd; cases hd
    exact absurd (isWs_iff.mpr hd') (by decide)
  have hcp := hw.1
  let P : FailProp := fun fs p ex => (p < pm ∨ p = pm ∧ ScriptFail t c fs p ex) ∧ DeclOk S X D ex
  let T : FailProp := fun fs p ex => p = pm ∧ ScriptFail t c fs p ex
  have hL : Low S X D pm P := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩
  have hG : Good S X D t pm P := ⟨hL, by omega, fun h => by omega⟩
  have hst : inStyle [(9, t), (6, 0)] = false := rfl
  have g : ∀ m (hm : m < 7), S[t + m]? = some ([60, 115, 99, 114, 105, 112, 116][m]) := fun m hm => litAt_get hl m (by simpa using hm)
  -- the script
  have x9 : J S X P T [(6, 0)] (.ref 9) t Γ none true := by
    refine .refN r9 (graft (es := [_, _, _, _]) hL (by omega) hst (fun i₁ Γ₁ x => ?_) (hB.within hm))
    obtain ⟨h1, h2⟩ := lit1_J x
    cases h2
    refine (J.seq (h₂ := true) (jlit1 h1) (.seqNo (.extNo hx ?_ ?_))).flag (by simp)
    · simp only [parserExternal, ite_true, hpos]
      exact ⟨.inr ⟨rfl, rfl, rfl⟩, declOk_of fun _ h => by cases h⟩
    · intro _
      simp only [parserExternal, ite_true, hpos]
      exact ⟨rfl, rfl, rfl⟩
  have x13 : J S X P T [(6, 0)] (.ref 13) t Γ none false := by
    have h2 := g 2 (by decide)
    refine .refN r13 (.seqNo (jlitLow hL ?_ (q := t + 2) (by omega) ?_ (by omega)))
    · cases hl' : litAt S false [60, 115, 116, 121, 108, 101] t with
      | false => rfl
      | true =>
        have := litAt_get hl' 2 (by decide)
        rw [h2] at this; cases this
    · intro d hd
      rw [h2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, ne_eq, Option.some.injEq]
      omega
  have x7 : Match grammar S X (.ref 7) t Γ (some (t + 7, Γ)) := by
    have h1 := litAt_cons.mp hl
    exact .ref (r := some (t + 7, Γ)) r7 (.seqOk (lit1_run h1.1) (.seqOk (.choiceOk (lit_run h1.2)) (.not (r := none) h8)))
  have hiter : J S X P T [(6, 0)] Level.root.iter t Γ none true :=
    (J.choiceR (h₁ := true) (h₂ := false) x9 (.choiceR (h₁ := false) (h₂ := false) x13
      (.seqNo (.notNo x7 (hL.not (by omega)) (by simp))))).flag (by simp)
  obtain ⟨rfl, hroot⟩ := root_run hA hG hat rfl (Nat.le_refl _) (.starEnd hiter)
  have x : J S X P T [] (.ref 6) 0 [] (some (t, [])) true := .refS r6 hroot
  obtain ⟨r', fl, h1, h2, h3, h4, ⟨y, hy, hmain⟩, h6⟩ := run_of_J hA.sound x
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; omega
  have hdc : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl
  have hall : ∀ z ∈ fl.fails, z.fail = ⟨.ext .program c, [(9, t), (6, 0)]⟩ := by
    intro z hz
    obtain ⟨h5, h6⟩ := h4 z hz
    generalize z.fail = x at h5 h6
    obtain ⟨ex, st⟩ := x
    simp only at h5 h6
    rw [h5, h6]
  subst h3
  have hps : fl.pos < S.size := by omega
  -- what is before the first token of the content
  have hprev : isAsciiLetter (cpAt S (fl.pos - 1)) = false ∧ cpAt S (fl.pos - 1) ≠ 35 ∧ cpAt S (fl.pos - 1) ≠ 58 ∧
      cpAt S (fl.pos - 1) ≠ 47 ∧ cpAt S (fl.pos - 1) ≠ 64 ∧ cpAt S (fl.pos - 1) ≠ 60 := by
    rcases Nat.lt_or_eq_of_le hcp with h | h
    · have h1 := isWs_cpAt.mpr (hw.2.1 (fl.pos - 1) (by omega) (by omega))
      generalize cpAt S (fl.pos - 1) = c at h1
      simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
      simp only [isAsciiLetter, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · rw [← h, cpAt_some hgt]; decide
  have htag : tagAt S fl.pos = none := by
    have hb1 : backWhile S isWs S.size fl.pos = c :=
      Pkg10TemplateTags02.backWhile_eq _ _ hcp (by omega) (fun q h1 h2 => isWs_cpAt.mpr (hw.2.1 q h1 h2))
        (.inr (by rw [cpAt_some hgt]; rfl))
    have hb2 : backWhile S isAsciiLetter S.size fl.pos = fl.pos :=
      Pkg10TemplateTags02.backWhile_eq _ _ (Nat.le_refl _) (by omega) (fun _ _ _ => by omega) (.inr hprev.1)
    unfold tagAt
    simp only [hb1, hb2, cpAt_some hgt]
    simp [hprev]
  have hcss : cssEof S fl.toFarthest = none := by
    have : (fl.toFarthest.fails.any fun x => x.stack.any (·.1 == NT.Css)) = false := by
      rw [List.any_eq_false]
      intro x hx
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by simpa [FarthestL.toFarthest] using hx
      rw [hall y hy]; simp [NT.Css]
    unfold cssEof
    simp only [this, Bool.not_false, Bool.or_true, ite_true]
  have hcont : ∀ x, contContext S fl.pos x = none := fun x => by unfold contContext; rw [htag]
  have hend : ((List.range (S.size - fl.pos)).any fun k => hasAt S (fl.pos + k) "</script") = true := by
    rw [List.any_eq_true]
    exact ⟨k - fl.pos, List.mem_range.mpr (by omega), by rw [show fl.pos + (k - fl.pos) = k by omega]; exact he⟩
  have hout : Around fl.pos [(9, t), (6, 0)] := by
    have hc' : Ctx fl.pos Level.root.kind [] := ⟨by simp [Base], rfl, fun _ f hf => by cases hf⟩
    exact (hc'.around 0).push (okFrame_other rfl) rfl
  have hblk : ∀ y ∈ fl.fails, blockCode S X ts fl.pos y.fail = none ∧ tagWeak S fl.pos y.fail = none ∧
      inCommentTag S fl.pos y.fail = false := by
    intro y hy
    rw [hall y hy]
    refine ⟨hout.code (.inl (by simp)), ?_, ?_⟩
    · unfold tagWeak eofInClause
      rw [hout.outside.inTag]
      have : ¬ fl.pos ≥ S.size := by omega
      simp [this]
    · unfold inCommentTag; rfl
  have hspec : specificCode S X fl.pos ⟨.ext .program c, [(9, t), (6, 0)]⟩ = none := by
    have h60 : (cpAt S (fl.pos - 1) == 60) = false := by simpa using hprev.2.2.2.2.2
    have ht : tagCode S fl.pos ⟨.ext .program c, [(9, t), (6, 0)]⟩ = none := by unfold tagCode; rw [htag]
    have hn : ¬ fl.pos ≥ S.size := by omega
    unfold specificCode
    simp only [hn, ite_false, hend, h60, ht]
    simp [NT.ScriptElement, NT.Identifier, NT.CssNth, NT.CssPseudoArguments, NT.CssComplexSelector, NT.CssPseudoComplexSelector,
      NT.CssPercentage, NT.CssSelectorList, NT.CssValueItem, NT.CssIdentifier, NT.EndTag, NT.StartTagItem, NT.Attribute,
      NT.ComponentStaticAttribute, NT.Css]
  have hdef : defaultCode S X ts fl.pos true ⟨.ext .program c, [(9, t), (6, 0)]⟩ = some "js_parse_error" := by
    unfold defaultCode
    simp [NT.IdentifierStart, NT.Identifier, parserExternal, extCode]
  have hcl : classifyNote S X ts D fl = "js_parse_error" := by
    refine classifyNote_eq ((classifyBlk_eq_int S X ts D fl hblk).trans ?_) (.inl rfl)
    have k2 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y _
      unfold Int.contPrecedence
      rw [hcont]
    have k3 : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail (specificCode S X fl.toFarthest.pos x.fail)).map
        (refineAuto S fl.toFarthest.pos x)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y hy
      rw [show fl.toFarthest.pos = fl.pos from rfl, hall y hy, hspec]
      unfold fixCont
      rw [hcont]; rfl
    unfold Int.classifyInt
    rw [hdc, hcss, k2]
    simp only
    unfold Int.classifyRest
    simp only [hcss, k3]
    cases h7 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.toFarthest.pos true) with
    | some d =>
      obtain ⟨x, hx, hxd⟩ := List.exists_of_findSome?_eq_some h7
      obtain ⟨z, hz, rfl⟩ : ∃ y ∈ fl.fails, y.fail = x := by simpa [FarthestL.toFarthest] using hx
      rw [hall z hz, show fl.toFarthest.pos = fl.pos from rfl, hdef] at hxd
      exact (Option.some.inj hxd).symm
    | none =>
      rw [List.findSome?_eq_none_iff] at h7
      have := h7 y.fail (by simp only [FarthestL.toFarthest]; exact List.mem_map_of_mem hy)
      rw [hall y hy, show fl.toFarthest.pos = fl.pos from rfl, hdef] at this; cases this
  unfold firstCode
  rw [h1]
  simp only [hr, hcl, Bool.false_eq_true, ite_false]

end SvelteSyntax.Pkg00Front06
