/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: `{#` in an attribute value and in the
  content of a `textarea` (block.invalid-placement). This module is about one attribute and one
  start tag: at an attribute whose value is open at `t`, where `{` immediately followed by `#`
  is (`AttrAt`), the attribute, whether a directive or not, and the start tag end before the value
  or before `t`, and the farthest failures are those of the expression at `#`.
-/
import SvelteSyntax.Pkg09ControlFlow01Code

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j k t e w p : Nat}
  {Γ Γ₁ : Env} {ts : Bool} {ex : Expected} {h : Bool} {a b : Expr} {r : Option (Nat × Env)}

/-- The code of block.invalid-placement. -/
def cPlace : String := "block_invalid_placement"

local notation "𝒫" => Allowed S X D ts (t + 1) cPlace
local notation "𝒯" => Gives S X ts (t + 1) cPlace

/-! ## Stacks outside block tags -/

/-- A stack outside every block tag, attribute expression and node at `t + 1`. -/
def Free (t : Nat) (stk : Stk) : Prop := (∀ f ∈ stk, (f.1 ≠ 64 ∧ f.1 ≠ 18) ∧ f ≠ (NT.Node, t + 1)) ∧ Outside stk

theorem Free.push {n q : Nat} (x : Free t stk)
    (hk : ((n != 64 && n != 18) && n != 16 && !(blockTags.contains n && !contents.contains n)) = true) :
    Free t ((n, q) :: stk) := by
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  refine ⟨fun f hf => ?_, x.2.push hk.2⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨hk.1.1, fun h => hk.1.2 (congrArg Prod.fst h)⟩
  · exact x.1 f hf

theorem Around.free (x : Around (t + 1) stk) : Free t stk := by
  refine ⟨fun f hf => ?_, x.outside⟩
  have := x.base f hf
  simp only [okFrame, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq] at this
  refine ⟨⟨this.1.1.1.1, this.1.1.2.2⟩, fun h => ?_⟩
  subst h
  rcases this.2 with h | h
  · exact h rfl
  · simp at h

theorem outside_unknown (x : Outside fs) : unknownType S ⟨ex, fs⟩ = none := by
  unfold unknownType
  cases hr : readTag fs with
  | none => simp only
  | some f =>
    have h1 := x f hr
    have h2 := (by decide : ∀ k ∈ contents, blocks.contains k = false) f.1 (List.contains_iff_mem.mp h1)
    simp only [h2, Bool.false_and, Bool.false_eq_true, ite_false]

theorem outside_inTag {pm : Nat} (x : Outside fs) : inTag S pm ⟨ex, fs⟩ = false := by
  unfold inTag
  cases hr : readTag fs with
  | none => simp only
  | some f =>
    have h1 := x f hr
    have h2 := (by decide : ∀ k ∈ contents, (blocks.contains k || closers.contains k) = false ∧
      (k == NT.AwaitBlockThen) = false ∧ (k == NT.AwaitBlockCatch) = false ∧
      (k == NT.IfBlockElseIf) = false) f.1 (List.contains_iff_mem.mp h1)
    simp only [h2, Bool.false_eq_true, ite_false]

/-- A failure at `t + 1` outside block tags and attribute expressions gives no code. -/
theorem Free.allowed (x : Free t fs) (h1 : ex ≠ .notMatched) (h2 : DeclOk S X D ex) : 𝒫 fs (t + 1) ex := by
  refine ⟨.inr ⟨rfl, .inl ?_⟩, h2⟩
  have h3 : invalidPlacement S ⟨ex, fs⟩ = none := by
    unfold invalidPlacement
    cases hf : fs.find? (fun f => f.1 == NT.AttributeValueExpression) with
    | none => simp only
    | some f =>
      have := List.find?_some hf
      exact absurd (by simpa using this) (x.1 f (List.mem_of_find?_eq_some hf)).1.1
  have h4 : unclosed S (t + 1) ⟨ex, fs⟩ = none := by
    unfold unclosed
    have : fs.contains (NT.Node, t + 1) = false := by
      cases hc : fs.contains (NT.Node, t + 1) with
      | false => rfl
      | true => exact absurd rfl (x.1 _ (List.contains_iff_mem.mp hc)).2
    have h0 : inComment (t + 1) ⟨ex, fs⟩ = false := by
      unfold inComment
      cases fs with
      | nil => rfl
      | cons f fs =>
        have h := (x.1 f List.mem_cons_self).1.2
        simp [h]
    rw [this, h0]; simp
  have h5 : misplaced S (t + 1) ⟨ex, fs⟩ = none := by
    unfold misplaced
    have : (ex == Expected.notMatched) = false := by
      cases ex <;> first | rfl | exact absurd rfl h1
    simp [this]
  unfold blockCode tagStrong
  rw [outside_unknown x.2, h3, h4, h5, outside_inTag x.2]
  rfl

theorem Free.lit (x : Free t fs) {cs : List Nat} {m : Nat} : 𝒫 fs (t + 1) (.lit cs m) :=
  x.allowed (by simp) (declOk_of fun _ h => by cases h)
theorem Free.cls (x : Free t fs) : 𝒫 fs (t + 1) .cls :=
  x.allowed (by simp) (declOk_of fun _ h => by cases h)

/-- The place of `{#` (block.invalid-placement): `{` at `t`, immediately followed by `#`, where no
    ECMAScript expression begins. -/
structure Hash (S : Array Nat) (X : Ext) (t : Nat) : Prop where
  brace : S[t]? = some 123
  hash : S[t + 1]? = some 35
  noExpr : X .expression (t + 1) = none

theorem Hash.run (hh : Hash S X t) : WsRun S (t + 1) (t + 1) :=
  ⟨Nat.le_refl _, fun _ h1 h2 => by omega, not_ws hh.hash rfl⟩

theorem ave_code (hh : Hash S X t) (x : Free t stk) :
    blockCode S X ts (t + 1) ⟨ex, (64, t) :: stk⟩ = some cPlace ∧
      blockCode S X ts (t + 1) ⟨ex, (0, t + 1) :: (64, t) :: stk⟩ = some cPlace := by
  have o1 : Outside ((64, t) :: stk) := x.2.push rfl
  have o2 : Outside ((0, t + 1) :: (64, t) :: stk) := o1.push rfl
  unfold blockCode invalidPlacement
  rw [outside_unknown o1, outside_unknown o2]
  simp [cpAt_some hh.brace, cpAt_some hh.hash, cPlace]

/-- **The expression at `{#`** (sec-attribute-values, block.invalid-placement): it does not match, and its
    farthest failures, at `#`, have the code. -/
theorem ave_no (hh : Hash S X t) (x : Free t stk) : J S X 𝒫 𝒯 stk (.ref 64) t Γ none true := by
  obtain ⟨h1, h2⟩ := ave_code (ts := ts) (ex := .cls) hh x
  have h3 : ∀ ex, blockCode S X ts (t + 1) ⟨ex, (64, t) :: stk⟩ = some cPlace := fun ex => (ave_code hh x).1
  refine .refN r64 ((J.seq (h₂ := true) (jlit1 hh.brace) (.seq (h₁ := false) (h₂ := true)
    (jws hh.run ⟨.inr ⟨rfl, .inr h2⟩, declOk_of fun _ h => by cases h⟩ (by simp)) (.seqNo ?_))).flag (by simp))
  have he : (if parserExternal .expression = true then extFailPos S (t + 1) else t + 1) = t + 1 := by
    simp [extFail_eq hh.hash rfl]
  refine .extNo hh.noExpr ?_ ?_ <;> rw [he]
  · exact ⟨.inr ⟨rfl, .inr (h3 _)⟩, declOk_of fun _ h => by cases h⟩
  · exact fun _ => ⟨rfl, .inl (h3 _)⟩

/-! ## Attribute values -/

section
variable (S X)

/-- `e` matches a whole number of times from `i` to `t` (sec-match step 10). -/
inductive Steps (e : Expr) (Γ : Env) : Nat → Nat → Prop
  | refl (i : Nat) : Steps e Γ i i
  | step {i k t : Nat} : Match grammar S X e i Γ (some (k, Γ)) → Steps e Γ k t → Steps e Γ i t

/-- The code points that end an unquoted value (`AttributeValueUnquotedEnd`, sec-attribute-values). -/
def endRs : List (Nat × Nat) := [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (34, 34), (39, 39),
  (60, 60), (61, 61), (62, 62), (96, 96), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233),
  (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)]

/-- One piece of a quoted value with the quote `q` (sec-attribute-values). -/
def quotedPiece (q : Nat) : Expr := .choice (.ref 64) (.cls true [(q, q), (123, 123)])

/-- One piece of an unquoted value (sec-attribute-values). -/
def unquotedPiece : Expr := .choice (.ref 64) (.seq (.not (.ref 63)) (.cls true [(123, 123)]))

/-- The attribute value that begins at `i` is open at `t` (sec-attribute-values): it is quoted and
    whole pieces are read from the quote to `t`, or it is not quoted and whole pieces are read
    from `i` to `t`. -/
inductive ValueAt (Γ : Env) (i t : Nat) : Prop
  | quoted {q : Nat} : q = 34 ∨ q = 39 → S[i]? = some q → Steps S X (quotedPiece q) Γ (i + 1) t → ValueAt Γ i t
  | unquoted : Steps S X unquotedPiece Γ i t → ValueAt Γ i t
end

theorem Steps.le (hA : Answers S X) (x : Steps S X a Γ i t) : i ≤ t := by
  induction x with
  | refl => exact Nat.le_refl _
  | step h1 _ ih => have := Match.le hA.sound h1 rfl; omega

theorem Steps.star {P T : FailProp} (hA : Answers S X) {n : Nat} (x : Steps S X a Γ i n) (hj : ∀ {i k}, k ≤ n → Match grammar S X a i Γ (some (k, Γ)) →
      J S X P T stk a i Γ (some (k, Γ)) false) (y : J S X P T stk a n Γ none h) :
    J S X P T stk (.star a) i Γ (some (n, Γ)) h := by
  induction x with
  | refl => exact .starEnd y
  | step h1 h2 ih => exact (J.starNext (hj (h2.le hA) h1) (ih hj y)).flag (by simp)

theorem clsStep_in {rs : List (Nat × Nat)} {c : Nat} (hc : S[i]? = some c) (hr : inRanges c rs = false) :
    clsStep S true rs i = some (i + 1) := by simp [clsStep, hc, hr]

theorem clsStep_out {rs : List (Nat × Nat)} (hr : ∀ c, S[i]? = some c → inRanges c rs = true) :
    clsStep S true rs i = none := by
  unfold clsStep
  cases hc : S[i]? with
  | none => rfl
  | some c => simp [hr c hc]

/-- A class that matches (sec-match step 2). -/
theorem cls_some {neg : Bool} {rs : List (Nat × Nat)} (hm : Match grammar S X (.cls neg rs) i Γ (some (k, Γ₁))) :
    clsStep S neg rs i = some k := by
  generalize hr : some (k, Γ₁) = r at hm
  cases hm with
  | cls => cases hc : clsStep S neg rs i with
    | none => rw [hc] at hr; simp at hr
    | some k' => rw [hc] at hr; simp at hr; rw [hr.1]

/-- An expression in an attribute value that is read before `t` (sec-attribute-values). -/
theorem ave_ok {P T : FailProp} {pm : Nat} (hA : Answers S X) (hL : Low S X D pm P)
    (hm : Match grammar S X (.ref 64) i Γ (some (k, Γ₁))) (hk : k ≤ pm) :
    J S X P T stk (.ref 64) i Γ (some (k, Γ)) false := by
  obtain ⟨-, Γ', m0⟩ := ref_some r64 hm
  obtain ⟨j1, Γ1, h1, m1⟩ := seq_some m0
  obtain ⟨hb, rfl, rfl⟩ := lit1_some h1
  obtain ⟨j2, Γ2, h2, m2⟩ := seq_some m1
  obtain ⟨hw, rfl⟩ := ws_some h2
  obtain ⟨j3, Γ3, h3, m3⟩ := seq_some m2
  obtain ⟨hx, rfl⟩ := ext_some h3
  obtain ⟨j4, Γ4, h4, m4⟩ := seq_some m3
  obtain ⟨hw', rfl⟩ := ws_some h4
  obtain ⟨hc, rfl, rfl⟩ := lit1_some m4
  have h5 := hw.1
  have h6 := hw'.1
  have h7 := (hA.sound .expression _ _ hx).1
  exact .refS r64 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false) (jws hw (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (.ext hx) (.seq (h₁ := false) (h₂ := false) (jws hw' (hL.cls (by omega)) (by simp))
      (jlit1 hc))))).flag (by simp))

/-- No expression begins at a code point other than `{`. -/
theorem ave_head {P T : FailProp} {pm : Nat} (hL : Low S X D pm P) (hi : i < pm) (hc : S[i]? ≠ some 123) :
    J S X P T stk (.ref 64) i Γ none false := .refN r64 (.seqNo (jlitHead hL hc hi))

/-- **A value that is open at `{#`** (sec-attribute-values, block.invalid-placement): it does not match
    (an unquoted value does not end before `{` either), and the failures at `#` have the code. -/
theorem value_dead (hA : Answers S X) (hh : Hash S X t) (hs : Free t stk) (hv : ValueAt S X Γ i t) :
    i ≤ t ∧ ∃ r, J S X 𝒫 𝒯 stk (.ref 62) i Γ r true ∧ r = none := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hs2 : Free t ((62, i) :: stk) := hs.push rfl
  cases hv with
  | @quoted q hq hi hst =>
    have hle := hst.le hA
    refine ⟨by omega, none, .refN r62 ?_, rfl⟩
    have hbody : J S X 𝒫 𝒯 ((62, i) :: stk) (.seq (.lit [q] false) (.seq (.star (quotedPiece q)) (.lit [q] false)))
        i Γ none true := by
      refine (J.seq (h₂ := true) (jlit1 hi) ((J.seq (h₁ := true) (h₂ := false) (hst.star hA ?_
        ((J.choiceR (h₁ := true) (h₂ := false) (ave_no hh hs2) (.clsNo (clsStep_out fun c hc => ?_) (hL.cls (by omega))
          (by simp))).flag (by simp))) (jlitHead hL ?_ (by omega))).flag (by simp))).flag (by simp)
      · intro i k hk hm
        cases hm with
        | choiceOk hm => exact .choiceL (ave_ok hA hL hm (by omega))
        | choiceNext h1 h2 =>
          have hc := cls_some h2
          have h123 : S[i]? ≠ some 123 := by
            intro h; simp [clsStep, h, inRanges] at hc
          have := (clsStep_eq hc).1
          exact (J.choiceR (h₁ := false) (h₂ := false) (ave_head hL (by omega) h123) (.cls hc)).flag (by simp)
      · rw [hh.brace] at hc; cases hc; simp [inRanges]
      · rw [hh.brace]; rcases hq with rfl | rfl <;> simp
    have h47 : J S X 𝒫 𝒯 ((62, i) :: stk) (.seq (.lit [47] false) (.and (.lit [62] false))) i Γ none false :=
      .seqNo (jlitHead hL (by rw [hi]; rcases hq with rfl | rfl <;> simp) (by omega))
    have h63 : ∃ p, Match grammar S X (.ref 63) i Γ (some p) := by
      have hm : Match grammar S X (.cls false endRs) i Γ _ := .cls
      rw [show clsStep S false endRs i = some (i + 1) by rcases hq with rfl | rfl <;> simp [clsStep, hi, inRanges, endRs]] at hm
      exact ⟨_, .ref r63 (.choiceNext (lit_norun (litAt_head (by rw [hi]; rcases hq with rfl | rfl <;> simp))) hm)⟩
    obtain ⟨p, h63⟩ := h63
    have hun : J S X 𝒫 𝒯 ((62, i) :: stk) (.seq (.plus unquotedPiece) (.not (.lit [123] false))) i Γ none false :=
      .seqNo (.plus (.seqNo (.choiceR (h₁ := false) (h₂ := false) (ave_head hL (by omega)
        (by rw [hi]; rcases hq with rfl | rfl <;> simp)) (.seqNo (.notNo h63 (hL.not (by omega)) (by simp))))))
    rcases hq with rfl | rfl
    · exact (J.choiceR (h₁ := false) (h₂ := true) h47 (.choiceR (h₁ := true) (h₂ := false) hbody (.choiceR (h₁ := false) (h₂ := false)
        (.seqNo (jlitHead hL (by rw [hi]; simp) (by omega))) hun))).flag (by simp)
    · exact (J.choiceR (h₁ := false) (h₂ := true) h47 (.choiceR (h₁ := false) (h₂ := true)
        (.seqNo (jlitHead hL (by rw [hi]; simp) (by omega))) (.choiceR (h₁ := true) (h₂ := false) hbody hun))).flag (by simp)
  | unquoted hst =>
    have hle := hst.le hA
    have hpiece : ∀ {i' k}, k ≤ t → Match grammar S X unquotedPiece i' Γ (some (k, Γ)) →
        J S X 𝒫 𝒯 ((62, i) :: stk) unquotedPiece i' Γ (some (k, Γ)) false := by
      intro i' k hk hm
      cases hm with
      | choiceOk hm => exact .choiceL (ave_ok hA hL hm (by omega))
      | choiceNext h1 h2 =>
        obtain ⟨j1, Γ1, h3, h4⟩ := seq_some h2
        have h63 : Match grammar S X (.ref 63) i' Γ none ∧ j1 = i' ∧ Γ1 = Γ := by
          generalize hr : some (j1, Γ1) = r at h3
          cases h3 with
          | @not _ _ _ r' hm =>
            cases r' with
            | none => simp at hr; exact ⟨hm, hr.1, hr.2⟩
            | some p => simp at hr
        obtain ⟨h63, rfl, rfl⟩ := h63
        have hc := cls_some h4
        have h123 : S[j1]? ≠ some 123 := by
          intro h; simp [clsStep, h, inRanges] at hc
        have := (clsStep_eq hc).1
        exact (J.choiceR (h₁ := false) (h₂ := false) (ave_head hL (by omega) h123)
          (.seq (h₁ := false) (h₂ := false) (.notOk h63) (.cls hc))).flag (by simp)
    have h63 : Match grammar S X (.ref 63) t Γ none := by
      have hm : Match grammar S X (.cls false endRs) t Γ _ := .cls
      rw [show clsStep S false endRs t = none by simp [clsStep, hh.brace, inRanges, endRs]] at hm
      exact .ref r63 (.choiceNext (lit_norun (litAt_head (by rw [hh.brace]; simp))) hm)
    have hend : J S X 𝒫 𝒯 ((62, i) :: stk) unquotedPiece t Γ none true :=
      (J.choiceR (h₁ := true) (h₂ := false) (ave_no hh hs2) (.seq (h₁ := false) (h₂ := false) (.notOk h63)
        (.clsNo (clsStep_out fun c hc => by rw [hh.brace] at hc; cases hc; rfl) (hL.cls (by omega)) (by simp)))).flag (by simp)
    -- the first code point is no quote, and `/` is not followed by `>`
    have hfirst : S[i]? ≠ some 34 ∧ S[i]? ≠ some 39 ∧ litAt S false [47, 62] i = false := by
      have key : Match grammar S X (.ref 63) i Γ none ∨ S[i]? = some 123 := by
        cases hst with
        | refl => exact .inr hh.brace
        | step h1 _ =>
          cases h1 with
          | choiceOk hm =>
            obtain ⟨-, _, m0⟩ := ref_some r64 hm
            obtain ⟨_, _, h1, -⟩ := seq_some m0
            exact .inr (lit1_some h1).1
          | choiceNext _ h2 =>
            obtain ⟨j1, Γ1, h3, h4⟩ := seq_some h2
            left
            generalize hr : some (j1, Γ1) = r at h3
            cases h3 with
            | @not _ _ _ r' hm =>
              cases r' with
              | none => exact hm
              | some p => simp at hr
      rcases key with key | key
      · have key := ref_none r63 key
        cases key with
        | choiceNext h1 h2 =>
        refine ⟨fun h => ?_, fun h => ?_, ?_⟩
        · have hm : Match grammar S X (.cls false endRs) i Γ _ := .cls
          rw [show clsStep S false endRs i = some (i + 1) by simp [clsStep, h, inRanges, endRs]] at hm
          cases hm.det h2
        · have hm : Match grammar S X (.cls false endRs) i Γ _ := .cls
          rw [show clsStep S false endRs i = some (i + 1) by simp [clsStep, h, inRanges, endRs]] at hm
          cases hm.det h2
        · cases hl : litAt S false [47, 62] i with
          | false => rfl
          | true => cases (lit_run (X := X) (Γ := Γ) hl).det h1
      · exact ⟨by rw [key]; simp, by rw [key]; simp, litAt_head (by rw [key]; simp)⟩
    have h47 : J S X 𝒫 𝒯 ((62, i) :: stk) (.seq (.lit [47] false) (.and (.lit [62] false))) i Γ none false := by
      by_cases hc : S[i]? = some 47
      · refine (J.seq (h₂ := false) (jlit1 hc) (.andNo (lit_norun ?_))).flag (by simp)
        cases hl : litAt S false [62] (i + 1) with
        | false => rfl
        | true => rw [litAt_cons.mpr ⟨hc, hl⟩] at hfirst; cases hfirst.2.2
      · exact .seqNo (jlitHead hL hc (by omega))
    have hq : ∀ {q b}, S[i]? ≠ some q → J S X 𝒫 𝒯 ((62, i) :: stk) (.seq (.lit [q] false) b) i Γ none false :=
      fun hc => .seqNo (jlitHead hL hc (by omega))
    have fin : J S X 𝒫 𝒯 ((62, i) :: stk) (.seq (.plus unquotedPiece) (.not (.lit [123] false))) i Γ none true →
        J S X 𝒫 𝒯 ((62, i) :: stk) rule62 i Γ none true := fun x =>
      (J.choiceR (h₁ := false) (h₂ := true) h47 (.choiceR (h₁ := false) (h₂ := true) (hq hfirst.1)
        (.choiceR (h₁ := false) (h₂ := true) (hq hfirst.2.1) x))).flag (by simp)
    -- an unquoted value does not end before `{`
    have hbr : J S X 𝒫 𝒯 ((62, i) :: stk) (.not (.lit [123] false)) t Γ none false :=
      .notNo (lit_run (X := X) (Γ := Γ) (litAt_cons.mpr ⟨hh.brace, rfl⟩)) (hL.not (by omega)) (by simp)
    refine ⟨hle, none, ?_, rfl⟩
    cases hst with
    | refl => exact .refN r62 (fin (.seqNo (.plus (.seqNo hend))))
    | @step _ k _ h1 h2 =>
      have := h2.le hA
      exact .refN r62 (fin ((J.seq (h₁ := true) (h₂ := false) (.plus ((J.seq (h₁ := false) (h₂ := true)
        (hpiece this h1) (h2.star hA hpiece hend)).flag (by simp))) hbr).flag (by simp)))

end SvelteSyntax.Pkg09ControlFlow01
