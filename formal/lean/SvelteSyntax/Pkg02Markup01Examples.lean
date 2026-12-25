/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the hypotheses of the theorems of
  `Pkg02Markup01Codes.lean`, `Pkg02Markup01Tags.lean` and `Pkg02Markup01Ends.lean` are satisfiable.

  Each example applies a theorem to a source text and proves every hypothesis of it, so it is also a
  proof of the code of that source text. `OneError` and `StopsAt` are decided from the run of the
  source text (`check_sound`), and `Reaches` by following a path of Match with the interpreter
  (`walk_sound`).
-/
import SvelteSyntax.Pkg02Markup01Errors
import SvelteSyntax.Pkg02Markup01SelfClosing
import SvelteSyntax.Parse

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-! ## Deciding the hypotheses -/

/-- Whether the source text stops at `p`, is rejected, and has no error of the first `n` rules there
    (`OneError`, sec-grammar-notation-syntax-errors), from its run. -/
def check (S : Array Nat) (X : Ext) (p n : Nat) : Bool :=
  let (r, fl) := runL S X (fuel S.size)
  !acceptedL S.size r && fl.pos == p && !fl.fails.isEmpty &&
    fl.fails.all (fun y => ((rules S X p).take n).all fun r => (r y).isNone) &&
    (List.range (S.size + 1)).all fun q => (Int.declFailCodeInt S X (fun _ => none) q).isNone

theorem path_le (hX : ExtSound External.mayBeEmpty S X) {stk e i Γ es s t q Δ}
    (h : Path grammar S X stk e i Γ es s t q Δ) : i ≤ S.size → q ≤ S.size := by
  induction h with
  | here => exact id
  | capture _ ih | seqL _ ih | choiceL _ ih | choiceR _ _ ih | opt _ ih | starIn _ ih | plus _ ih
  | call _ _ ih => exact ih
  | seqR hm _ ih | starNext hm _ ih => exact fun hi => ih (Match.bound hX hm.toMatch hi rfl)

theorem check_sound (hX : ExtSound External.mayBeEmpty S X) {p n : Nat} (h : check S X p n = true) :
    StopsAt S X p ∧ OneError S X (fun _ => none) p n := by
  have hstep := runL_step S X hX
  obtain ⟨r0, hr0, hm⟩ := runL_result S X hX
  unfold check at h
  generalize runL S X (fuel S.size) = R at hstep hr0 h
  obtain ⟨r, fl⟩ := R
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.mem_range,
    Option.isNone_iff_eq_none] at h hstep hr0
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst hr0 h2
  obtain ⟨y, hy⟩ : ∃ y, y ∈ fl.fails := by
    cases hf : fl.fails with
    | nil => rw [hf] at h3; cases h3
    | cons y l => exact ⟨y, List.mem_cons_self ..⟩
  have honly : ∀ y ∈ fl.fails, Fails S X fl.pos y := by
    intro y hy
    rcases hstep.only y hy with ⟨h, -⟩ | h
    · cases h
    · exact h
  refine ⟨⟨⟨y, honly y hy⟩, fun q z hz => ?_⟩, ⟨fun _ => ?_, ?_, ?_⟩⟩
  · rcases hstep.all q z hz with h | ⟨h, -⟩ <;> omega
  · rintro ⟨Γ, hΓ⟩
    have := hm.det hΓ
    cases r0 with
    | none => cases this
    | some j =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      simp [acceptedL, this.1] at h1
  · rintro s q Δ ⟨es, hq⟩ -
    exact h5 q (Nat.lt_succ_of_le (path_le hX hq (Nat.zero_le _)))
  · intro z hz r hr
    rcases hstep.all _ z hz with h | ⟨-, h⟩
    · omega
    · exact h4 z h r hr

/-- A step of a path of Match: into the expression (`down`), or past its first part (`over`:
    sec-match steps 7.b, 8.b and 10). -/
inductive Dir where
  | down | over
deriving DecidableEq, Repr

deriving instance DecidableEq for Expr

/-- Where a path of Match arrives: the invocations, the expression, the position and the
    environment. -/
structure Place where
  stk : List (Nat × Nat)
  e : Expr
  i : Nat
  Γ : Env
deriving DecidableEq

/-- One step of a path (sec-match), computed with the interpreter. -/
def Place.go (S : Array Nat) (X : Ext) (P : Place) : Dir → Option Place
  | .down =>
    match P.e with
    | .ref k => (grammar.rules[k]?).map fun b => { P with stk := (k, P.i) :: P.stk, e := b }
    | .capture _ a | .opt a | .star a | .seq a _ | .choice a _ => some { P with e := a }
    | .plus a => some { P with e := .seq a (.star a) }
    | _ => none
  | .over =>
    match P.e with
    | .seq a b =>
      match interp grammar S X (fuel S.size) a P.i P.Γ with
      | some (some (j, Δ, _)) => some { P with e := b, i := j, Γ := Δ }
      | _ => none
    | .choice a b =>
      match interp grammar S X (fuel S.size) a P.i P.Γ with
      | some none => some { P with e := b }
      | _ => none
    | .star a =>
      match interp grammar S X (fuel S.size) a P.i P.Γ with
      | some (some (j, Δ, _)) => some { P with i := j, Γ := Δ }
      | _ => none
    | _ => none

/-- The steps `ds` from the start of the match of the source text. -/
def walk (S : Array Nat) (X : Ext) (ds : List Dir) : Option Place :=
  ds.foldlM (Place.go S X) { stk := [], e := .ref goal, i := 0, Γ := [] }

def Place.Reached (S : Array Nat) (X : Ext) (P : Place) : Prop := Reaches S X P.stk P.e P.i P.Γ

theorem Place.go_sound {P Q : Place} {d : Dir} (h : P.go S X d = some Q) (hP : P.Reached S X) :
    Q.Reached S X := by
  obtain ⟨stk, e, i, Γ⟩ := P
  unfold Place.Reached at hP ⊢
  simp only at hP
  cases d with
  | down =>
    cases e <;> simp only [Place.go, reduceCtorEq] at h
    case ref k =>
      cases hk : grammar.rules[k]? with
      | none => rw [hk] at h; cases h
      | some b => rw [hk] at h; cases h; exact hP.call hk
    all_goals cases h
    · exact hP.step (.capture .here)
    · exact hP.first
    · exact hP.left
    · exact hP.step (.opt .here)
    · exact hP.step (.starIn .here)
    · exact hP.step (.plus .here)
  | over =>
    cases e <;> simp only [Place.go, reduceCtorEq] at h
    case seq a b =>
      generalize hi : interp grammar S X (fuel S.size) a i Γ = r at h
      split at h
      · cases h
        exact hP.next (by simpa [strip] using interp_sound_match hi)
      · cases h
    case choice a b =>
      generalize hi : interp grammar S X (fuel S.size) a i Γ = r at h
      split at h
      · cases h
        exact hP.right (by simpa [strip] using interp_sound_match hi)
      · cases h
    case star a =>
      generalize hi : interp grammar S X (fuel S.size) a i Γ = r at h
      split at h
      · cases h
        obtain ⟨es, he⟩ := Match.toMatchE (interp_sound_match hi) _ _ rfl stk
        exact hP.step (.starNext he .here)
      · cases h

theorem walk_sound {ds : List Dir} {P : Place} (h : walk S X ds = some P) :
    Reaches S X P.stk P.e P.i P.Γ := by
  unfold walk at h
  have : ∀ (ds : List Dir) (Q : Place), Q.Reached S X → ds.foldlM (Place.go S X) Q = some P →
      P.Reached S X := by
    intro ds
    induction ds with
    | nil => intro Q hQ h; cases h; exact hQ
    | cons d ds ih =>
      intro Q hQ h
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨R, h1, h2⟩ := h
      exact ih R (Place.go_sound h1 hQ) h2
  exact this ds { stk := [], e := .ref goal, i := 0, Γ := [] } ⟨[], .here⟩ h

/-- The code points of an example (sec-grammar-notation-semantics). -/
def src (s : String) : Array Nat := (s.toList.map Char.toNat).toArray

/-- The answers of the external nonterminals for an example: the letters of ASCII, the ends of the
    expressions of the example, and no other match (sec-external-nonterminals). -/
def answers (S : Array Nat) (exprs : List (Nat × Nat)) : Ext :=
  guardExt S fun x i =>
    match x with
    | .unicodeIDStart => if isAsciiLetter (cpAt S i) then some (i + 1) else none
    | .unicodeIDContinue => if isAsciiLetter (cpAt S i) then some (i + 1) else none
    | .unicodeUppercaseLetter => if 65 ≤ cpAt S i && cpAt S i ≤ 90 then some (i + 1) else none
    | .expression => exprs.lookup i
    | _ => none

theorem answers_sound (S : Array Nat) (es : List (Nat × Nat)) :
    ExtSound External.mayBeEmpty S (answers S es) := guardExt_sound S _

/-- The steps of a path, written with `d` for `down` and `o` for `over`. -/
def dirs (s : String) : List Dir := s.toList.map fun c => if c = 'd' then .down else .over

/-- `walk_sound` for a place given by its parts. -/
theorem reached (ds : String) {stk e i Γ} (h : walk S X (dirs ds) = some ⟨stk, e, i, Γ⟩) :
    Reaches S X stk e i Γ := walk_sound h

/-- A run of white space, decided (sec-white-space). -/
theorem wsRun_check {i j : Nat} (h : (decide (i ≤ j) &&
    (List.range j).all (fun k => decide (k < i) || isWs (cpAt S k)) && !isWs (cpAt S j)) = true) :
    WsRun S i j := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun k h1 h2 => ?_, ?_⟩
  · rcases h.1.2 k h2 with h3 | h3
    · omega
    · exact wsAt_iff.mpr h3
  · rw [wsAt_iff, h.2]; simp

/-- Matches found with the interpreter (sec-match). -/
theorem matched {e i Γ r} (h : (interp grammar S X (fuel S.size) e i Γ).map strip = some r) :
    Match grammar S X e i Γ r := by
  cases hi : interp grammar S X (fuel S.size) e i Γ with
  | none => rw [hi] at h; cases h
  | some r0 => rw [hi] at h; cases h; exact interp_sound_match hi

/-- A path that fails at the farthest position in an end tag, decided from the run; the end tag and
    lastAutoClosed are the same for all of them (`StopsInEndTag`). -/
def checkEnd (S : Array Nat) (X : Ext) (p t : Nat) (L : Option AutoClosed) : Bool :=
  let fl := (runL S X (fuel S.size)).2
  fl.fails.any (fun y => endTagOf S p y.fail == some t) &&
    fl.fails.all fun y => match endTagOf S p y.fail with
      | some t' => t' == t && decide (y.last = L)
      | none => true

theorem checkEnd_sound (hX : ExtSound External.mayBeEmpty S X) {p t : Nat} {L : Option AutoClosed}
    (hs : StopsAt S X p) (h : checkEnd S X p t L = true) : StopsInEndTag S X p t L := by
  have hm := mem_fails_iff S X hX hs
  simp only [checkEnd, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨y, hy, ht⟩, h2⟩ := h
  refine ⟨hs, ⟨y, (hm y).mp hy, ht⟩, fun z t' hz hzt => ?_⟩
  have := h2 z ((hm z).mpr hz)
  rw [hzt] at this
  simpa using this

/-! ## The examples -/

/-- No answers for declarations. -/
def noDecl : DeclOracle := fun _ => none

set_option maxRecDepth 100000

/-- `comment_unterminated`: `<!--a`. -/
theorem ex_comment (XTs : Option Ext) : syntaxCode (src "<!--a") (answers (src "<!--a") []) XTs noDecl =
    some (withRetry (src "<!--a") (answers (src "<!--a") []) XTs "expected_token") := by
  have hX := answers_sound (src "<!--a") []
  have hc := (check_sound hX (p := 5) (n := 0) (by decide +kernel)).2
  refine comment_unterminated hX XTs hc.noDecl (s := [(16, 0), (6, 0)]) (i := 0) (Δ := [])
    (reached "ddooodod" (by decide +kernel)) (by decide +kernel) (fun k hk => ?_) (by decide +kernel)
  cases hh : hasAt (src "<!--a") k "-->" with
  | false => rfl
  | true =>
    rw [hasAt_eq] at hh
    have := text_bound (c := 45) (cps := [45, 62]) hh
    have : (src "<!--a").size = 5 := by decide +kernel
    simp only [List.length_cons, List.length_nil] at *
    omega

/-- `comment_at_end`: `<!--`. -/
theorem ex_comment_end (XTs : Option Ext) :
    syntaxCode (src "<!--") (answers (src "<!--") []) XTs noDecl = some "unexpected_eof" := by
  have hX := answers_sound (src "<!--") []
  have hc := (check_sound hX (p := 4) (n := 1) (by decide +kernel)).2
  exact comment_at_end hX XTs hc.noDecl (s := [(16, 0), (6, 0)]) (i := 0) (Δ := [])
    (reached "ddooodod" (by decide +kernel)) (by decide +kernel) (by decide +kernel) hc.before

/-- `ends_after_lt`: `a<`. -/
theorem ex_lt (XTs : Option Ext) :
    syntaxCode (src "a<") (answers (src "a<") []) XTs noDecl = some "unexpected_eof" := by
  have hX := answers_sound (src "a<") []
  exact ends_after_lt hX XTs (s := [(6, 0)]) (i := 1) (Δ := [])
    (reached "dodooo" (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (check_sound hX (by decide +kernel)).2

/-- `startTag_ends`, `ends_in_start_tag`: `<p a`. -/
theorem ex_startTag (XTs : Option Ext) :
    syntaxCode (src "<p a") (answers (src "<p a") []) XTs noDecl = some "unexpected_eof" := by
  have hX := answers_sound (src "<p a") []
  have h := startTag_ends (S := (src "<p a")) (X := answers (src "<p a") []) (s := [(25, 0), (21, 0), (16, 0), (6, 0)])
    (i := 2) (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoood" (by decide +kernel)) (matched (by decide +kernel))
  exact ends_in_start_tag hX XTs (k := NT.StartTag) (by decide) h (check_sound hX (by decide +kernel)).2

/-- `value_eof`: `<p a="b`. -/
theorem ex_value (XTs : Option Ext) :
    syntaxCode (src "<p a=\"b") (answers (src "<p a=\"b") []) XTs noDecl = some "unexpected_eof" := by
  have hX := answers_sound (src "<p a=\"b") []
  exact value_eof hX XTs (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (v := 5) (c := 34) (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodoooodoo" (by decide +kernel)) (by decide +kernel)
    (by decide) (.inl ⟨34, .inl rfl, rfl, matched (by decide +kernel)⟩)
    (check_sound hX (by decide +kernel)).2

/-- `value_eof`, an unquoted value: `<p a=b`. -/
theorem ex_value_unquoted (XTs : Option Ext) :
    syntaxCode (src "<p a=b") (answers (src "<p a=b") []) XTs noDecl = some "unexpected_eof" := by
  have hX := answers_sound (src "<p a=b") []
  exact value_eof hX XTs (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (v := 5) (c := 98) (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodoooodoo" (by decide +kernel)) (by decide +kernel)
    (by decide) (.inr ⟨by decide, by decide, matched (by decide +kernel)⟩)
    (check_sound hX (by decide +kernel)).2

/-- `textarea_ends`, `ends_in_textarea`: `<textarea>a`. -/
theorem ex_textarea (XTs : Option Ext) : syntaxCode (src "<textarea>a") (answers (src "<textarea>a") [])
    XTs noDecl = some "unexpected_eof" := by
  have hX := answers_sound (src "<textarea>a") []
  have h := textarea_ends (S := (src "<textarea>a")) (X := answers (src "<textarea>a") []) (s := [(25, 0), (21, 0), (16, 0), (6, 0)])
    (j := 10) (k := 11) (Δ := [(0, src "textarea" |>.toList)]) (Δ' := [(0, src "textarea" |>.toList)])
    (reached "ddooodooddooodoodooooood" (by decide +kernel)) (matched (by decide +kernel))
    (by decide +kernel)
  have hend : Match grammar (src "<textarea>a") (answers (src "<textarea>a") [])
      (.ref NT.RegularElementTextareaEnd) 11 [(0, src "textarea" |>.toList)] none := matched (by decide +kernel)
  rcases h with ⟨r, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · cases h.det hend
  · exact absurd h (by decide +kernel)
  · exact ends_in_textarea hX XTs h (check_sound hX (by decide +kernel)).2

/-- `startTag_end_missing`: `<p "`. -/
theorem ex_startTag_end : syntaxCode (src "<p \"") (answers (src "<p \"") []) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<p \"") []
  have hc := check_sound hX (p := 3) (n := 11) (by decide +kernel)
  exact startTag_end_missing hX none (k := NT.RegularElement) (i := 0) (by decide)
    (s := [(21, 0), (16, 0), (6, 0)]) (j := 2) (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (t := .choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref 47)
      (.choice (.ref 24) (.choice (.and (.ref 36)) (.ref 31))))))
    (reached "ddooodooddooodooooodooo" (by decide +kernel)) (matched (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc.1 hc.2

/-- `slash_space`: `<p / >`. -/
theorem ex_slash : syntaxCode (src "<p / >") (answers (src "<p / >") []) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<p / >") []
  have hc := check_sound hX (p := 4) (n := 8) (by decide +kernel)
  exact slash_space hX none (s := [(55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3) (Δ := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddo" (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    hc.1 hc.2

/-- `quote_without_equals`: `<p a"b">`. -/
theorem ex_quote : syntaxCode (src "<p a\"b\">") (answers (src "<p a\"b\">") []) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<p a\"b\">") []
  have hc := check_sound hX (p := 4) (n := 10) (by decide +kernel)
  exact quote_without_equals hX none (s := [(56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3) (j := 4) (u := 4)
    (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooo" (by decide +kernel)) (by decide +kernel)
    (matched (by decide +kernel)) (wsRun_check (by decide +kernel)) (by decide +kernel) hc.1 hc.2

/-- `empty_shorthand`: `<p {}>`. -/
theorem ex_empty_shorthand (XTs : Option Ext) :
    syntaxCode (src "<p {}>") (answers (src "<p {}>") []) XTs noDecl =
      some "attribute_empty_shorthand" := by
  have hX := answers_sound (src "<p {}>") []
  have hc := check_sound hX (p := 4) (n := 7) (by decide +kernel)
  exact empty_shorthand hX XTs (s := [(55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3) (v := 4) (Δ := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddo" (by decide +kernel)) (by decide +kernel)
    (wsRun_check (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc.1 hc.2

/-- `empty_shorthand_none`: `AsciiStart` holds for the answers of the examples. -/
theorem ex_asciiStart : AsciiStart (src "<p {}>") (answers (src "<p {}>") []) := by
  intro q r h
  by_cases hq : q < 6
  · have : ∀ q < 6, ∀ r, answers (src "<p {}>") [] .unicodeIDStart q = some r → r = q + 1 ∧
        ∃ c, (src "<p {}>")[q]? = some c ∧ c < 0x110000 ∧ (c < 128 → isAsciiLetter c = true) := by
      intro q hq r h
      have h1 : ∀ q < 6, q ≠ 1 → answers (src "<p {}>") [] .unicodeIDStart q = none := by decide +kernel
      have h2 : answers (src "<p {}>") [] .unicodeIDStart 1 = some 2 := by decide +kernel
      by_cases h0 : q = 1
      · subst h0
        rw [h2] at h; cases h
        exact ⟨rfl, 112, by decide +kernel, by decide, by decide⟩
      · rw [h1 q hq h0] at h; cases h
    exact this q hq r h
  · obtain ⟨h1, h2, h3⟩ := answers_sound (src "<p {}>") [] _ _ _ h
    have : (src "<p {}>").size = 6 := by decide +kernel
    have h4 := h3 (by omega)
    cases h4

/-- `reserved_shorthand`: `<p {if}>`. -/
theorem ex_reserved_shorthand (XTs : Option Ext) :
    syntaxCode (src "<p {if}>") (answers (src "<p {if}>") []) XTs noDecl =
      some "unexpected_reserved_word" := by
  have hX := answers_sound (src "<p {if}>") []
  have hc := check_sound hX (p := 4) (n := 6) (by decide +kernel)
  exact (reserved_shorthand hX XTs (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3) (v := 4) (Δ := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodd" (by decide +kernel)) (by decide +kernel)
    (wsRun_check (by decide +kernel)) ⟨(6, [(0, [112])]), matched (by decide +kernel)⟩).2 hc.1 hc.2

/-- `shorthand_brace`: `<p {a.b}>`. -/
theorem ex_shorthand_brace : syntaxCode (src "<p {a.b}>") (answers (src "<p {a.b}>") []) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<p {a.b}>") []
  have hc := check_sound hX (p := 5) (n := 3) (by decide +kernel)
  exact (shorthand_brace hX none (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3) (v := 4) (j := 5) (u := 5) (Δ := [(0, [112])])
    (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodd" (by decide +kernel)) (by decide +kernel)
    (wsRun_check (by decide +kernel)) (matched (by decide +kernel)) (wsRun_check (by decide +kernel))
    (by decide +kernel)).2 hc.1 hc.2

/-- `empty_value`: `<p a=>`. -/
theorem ex_empty_value (XTs : Option Ext) : syntaxCode (src "<p a=>") (answers (src "<p a=>") []) XTs
    noDecl = some "expected_attribute_value" := by
  have hX := answers_sound (src "<p a=>") []
  have hc := check_sound hX (p := 5) (n := 9) (by decide +kernel)
  exact (empty_value hX XTs (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (v := 5) (c := 62) (Δ := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodoooodoo" (by decide +kernel)) (by decide +kernel)
    (by decide)).2 hc.1 hc.2

/-- `value_chunk_unquoted`, `chunk_placement`: `<p a={#b}>`. -/
theorem ex_value_block (XTs : Option Ext) : syntaxCode (src "<p a={#b}>") (answers (src "<p a={#b}>") [])
    XTs noDecl = some "block_invalid_placement" := by
  have hX := answers_sound (src "<p a={#b}>") []
  have hc := check_sound hX (p := 6) (n := 2) (by decide +kernel)
  have h := (value_chunk_unquoted (S := (src "<p a={#b}>")) (X := answers (src "<p a={#b}>") []) (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (v := 5) (t := 5)
    (c := 123) (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodoooodoo" (by decide +kernel)) (by decide +kernel)
    (by decide) (matched (by decide +kernel))).1
  exact chunk_placement hX XTs (c := 35) h (by decide +kernel) (by decide +kernel) (.inl rfl) hc.1 hc.2

/-- `value_chunk`, `chunk_placement`: `<p a="{@b}">`. -/
theorem ex_value_tag (XTs : Option Ext) : syntaxCode (src "<p a=\"{@b}\">")
    (answers (src "<p a=\"{@b}\">") []) XTs noDecl = some "tag_invalid_placement" := by
  have hX := answers_sound (src "<p a=\"{@b}\">") []
  have hc := check_sound hX (p := 7) (n := 2) (by decide +kernel)
  have h := (value_chunk (S := (src "<p a=\"{@b}\">")) (X := answers (src "<p a=\"{@b}\">") []) (s := [(58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (v := 5) (t := 6)
    (q := 34) (Δ := [(0, [112])]) (Δ' := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodoooodoo" (by decide +kernel)) (.inl rfl)
    (by decide +kernel) (matched (by decide +kernel))).1
  exact chunk_placement hX XTs (c := 64) h (by decide +kernel) (by decide +kernel) (.inr rfl) hc.1 hc.2

/-- `textarea_block`: `<textarea>{@b}`. -/
theorem ex_textarea_block (XTs : Option Ext) : syntaxCode (src "<textarea>{@b}")
    (answers (src "<textarea>{@b}") []) XTs noDecl = some "tag_invalid_placement" := by
  have hX := answers_sound (src "<textarea>{@b}") []
  have hc := check_sound hX (p := 11) (n := 2) (by decide +kernel)
  exact textarea_block hX XTs (c := 64) (s := [(25, 0), (21, 0), (16, 0), (6, 0)]) (j := 10) (t := 10)
    (Δ := [(0, src "textarea" |>.toList)]) (Δ' := [(0, src "textarea" |>.toList)])
    (reached "ddooodooddooodoodooooood" (by decide +kernel)) (matched (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (.inr rfl) hc.1 hc.2

/-- `brace_missing`: `{x y}`. -/
theorem ex_brace : syntaxCode (src "{x y}") (answers (src "{x y}") [(1, 2)]) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "{x y}") [(1, 2)]
  have hc := check_sound hX (p := 3) (n := 3) (by decide +kernel)
  exact brace_missing hX none (a := 1) (j := 2) (u := 3)
    (atExpression_tag (s := [(16, 0), (6, 0)]) (i := 0) (Δ := [])
      (reached "ddooodooooo" (by decide +kernel)) (by decide +kernel) (wsRun_check (by decide +kernel))
      (matched (by decide +kernel)))
    (by decide +kernel) (wsRun_check (by decide +kernel)) (by decide +kernel) hc.1 hc.2

/-- `expression_error`: `<p>{x</p>`, where `x</p>` begins a comparison with an unterminated regular
    expression, so that `@Expression` does not match (markup.error.expression-runs-on). -/
theorem ex_runs_on (XTs : Option Ext) : syntaxCode (src "<p>{x</p>") (answers (src "<p>{x</p>") []) XTs
    noDecl = some "js_parse_error" := by
  have hX := answers_sound (src "<p>{x</p>") []
  have hc := check_sound hX (p := 4) (n := 4) (by decide +kernel)
  exact expression_error hX XTs (a := 4)
    (atExpression_tag (s := [(16, 3), (47, 3), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3)
      (Δ := [(0, [112])])
      (reached "ddooodooddooodooooodoooooodddoodooooo" (by decide +kernel)) (by decide +kernel)
      (wsRun_check (by decide +kernel)) (matched (by decide +kernel)))
    (by rw [wsAt_iff]; decide +kernel) (by decide +kernel) hc.1 hc.2

/-- `empty_tag_node`, `empty_tag`: `{}`. -/
theorem ex_empty_tag (XTs : Option Ext) : syntaxCode (src "{}") (answers (src "{}") []) XTs noDecl =
    some "js_parse_error" := by
  have hX := answers_sound (src "{}") []
  have hc := check_sound hX (p := 1) (n := 4) (by decide +kernel)
  refine (empty_tag hX XTs (a := 1) (empty_tag_node hX (s := [(6, 0)]) (i := 0) (Δ := [])
    (reached "ddooo" (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (wsRun_check (by decide +kernel)) (by decide +kernel) (fun q _ => ?_)).2 hc.1 hc.2
  simp [answers, guardExt]

/-- `atExpression_value`, `expression_error`: `<p a={}>`. -/
theorem ex_empty_value_expression (XTs : Option Ext) : syntaxCode (src "<p a={}>")
    (answers (src "<p a={}>") []) XTs noDecl = some "js_parse_error" := by
  have hX := answers_sound (src "<p a={}>") []
  have hc := check_sound hX (p := 6) (n := 4) (by decide +kernel)
  exact expression_error hX XTs (a := 6)
    (atExpression_value (s := [(62, 5), (58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)])
      (i := 5) (Δ := [(0, [112])])
      (reached "ddooodooddooodooooodoooddddodoooodoooodoodooodddd" (by decide +kernel)) (by decide +kernel)
      (wsRun_check (by decide +kernel)))
    (by rw [wsAt_iff]; decide +kernel) (by decide +kernel) hc.1 hc.2

/-- `value_self_closing`: `<p a={/>`, where the parse fails in the regular expression that begins at 6
    (markup.error.expression-runs-on, the exception). -/
theorem ex_self_closing : markupSyntaxCode (src "<p a={/>") (answers (src "<p a={/>") []) none noDecl
    (· == 6) = some "expected_token" := by
  have hX := answers_sound (src "<p a={/>") []
  have hc := check_sound hX (p := 6) (n := 4) (by decide +kernel)
  exact value_self_closing hX none (a := 6)
    (s := [(62, 5), (58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)])
    (i := 5) (Δ := [(0, [112])])
    (reached "ddooodooddooodooooodoooddddodoooodoooodoodooodddd" (by decide +kernel)) (by decide +kernel)
    (wsRun_check (by decide +kernel)) (by decide +kernel) hc.1 hc.2 (by decide) rfl

/-- `expression_runs_on`: `<p>{x</p>`, where the parse fails at no `/>`. -/
theorem ex_runs_on_tag (XTs : Option Ext) : markupSyntaxCode (src "<p>{x</p>")
    (answers (src "<p>{x</p>") []) XTs noDecl (fun _ => false) = some "js_parse_error" := by
  rw [markupSyntaxCode_no_slash XTs noDecl (fun _ => rfl)]; exact ex_runs_on XTs

/-- `atExpression_spread`, `brace_missing`: `<p {...x y}>`. -/
theorem ex_spread : syntaxCode (src "<p {...x y}>") (answers (src "<p {...x y}>") [(7, 8)]) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<p {...x y}>") [(7, 8)]
  have hc := check_sound hX (p := 9) (n := 3) (by decide +kernel)
  exact brace_missing hX none (a := 7) (j := 8) (u := 9)
    (atExpression_spread (s := [(56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (i := 3) (a := 4) (Δ := [(0, [112])])
      (reached "ddooodooddooodooooodoooddddodood" (by decide +kernel)) (by decide +kernel)
      (wsRun_check (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (wsRun_check (by decide +kernel)) (by decide +kernel) hc.1 hc.2

/-- `reserved_not_expression`, `reserved_node`: the reserved start `:` of `{ :a}`, which no `Block`
    and no `SpecialTag` begins with, so that no node matches there. -/
theorem ex_reserved (r : Nat × Env) : ¬ Match grammar (src "{ :a}") (answers (src "{ :a}") [])
    (.ref NT.Node) 0 [] (some r) := by
  have hX := answers_sound (src "{ :a}") []
  rw [reserved_node hX (a := 2) (by decide +kernel) (wsRun_check (by decide +kernel))
    (.inr (.inl (by decide +kernel)))]
  have h1 : Match grammar (src "{ :a}") (answers (src "{ :a}") []) (.ref NT.Block) 0 [] none :=
    matched (by decide +kernel)
  have h2 : Match grammar (src "{ :a}") (answers (src "{ :a}") []) (.ref NT.SpecialTag) 0 [] none :=
    matched (by decide +kernel)
  rintro (h | ⟨-, h⟩)
  · cases h.det h1
  · cases h.det h2

/-- `block_tag_in_element`: `{#if x}<b>{/if}`. -/
theorem ex_block_close (XTs : Option Ext) : syntaxCode (src "{#if x}<b>{/if}")
    (answers (src "{#if x}<b>{/if}") [(5, 6)]) XTs noDecl = some "block_unexpected_close" := by
  have hX := answers_sound (src "{#if x}<b>{/if}") [(5, 6)]
  have hc := check_sound hX (p := 11) (n := 14) (by decide +kernel)
  exact block_tag_in_element hX XTs (c := 47) (t := 10) (u := 11) (Δ := [(0, [98])])
    (s := [(15, 10), (25, 7), (21, 7), (16, 7), (15, 7), (66, 0), (65, 0), (16, 0), (6, 0)])
    (reached "ddooodoooddddoooooooddddooddooodoooooooooooooooooooddd" (by decide +kernel))
    (by decide +kernel) (wsRun_check (by decide +kernel)) (by decide +kernel)
    (.inr ⟨rfl, by decide +kernel, by decide +kernel⟩) (by decide +kernel) hc.1 hc.2

/-- `element_unclosed`: `<p>`. -/
theorem ex_unclosed (XTs : Option Ext) : syntaxCode (src "<p>") (answers (src "<p>") []) XTs noDecl =
    some "element_unclosed" := by
  have hX := answers_sound (src "<p>") []
  exact element_unclosed hX XTs (s := [(47, 3), (25, 0), (21, 0), (16, 0), (6, 0)]) (Δ := [(0, [112])])
    (reached "ddooodooddooodooooodoooooodddoo" (by decide +kernel)) (by decide +kernel)
    (check_sound hX (by decide +kernel)).2

/-- `block_unclosed`: `<p>{#if x}`, a block inside a regular element. -/
theorem ex_block_unclosed (XTs : Option Ext) : syntaxCode (src "<p>{#if x}")
    (answers (src "<p>{#if x}") [(8, 9)]) XTs noDecl = some "block_unclosed" := by
  have hX := answers_sound (src "<p>{#if x}") [(8, 9)]
  exact block_unclosed hX XTs (k := NT.IfBlock) (Δ := [(0, [112])])
    (s := [(15, 10), (66, 3), (65, 3), (16, 3), (47, 3), (25, 0), (21, 0), (16, 0), (6, 0)])
    (reached "ddooodooddooodooooodoooooodddoodoooddddoooooooddd" (by decide +kernel)) (by decide +kernel)
    (check_sound hX (by decide +kernel)).2

/-- `empty_name`: `< p>`. -/
theorem ex_empty_name (XTs : Option Ext) : syntaxCode (src "< p>") (answers (src "< p>") []) XTs noDecl =
    some "tag_invalid_name" := by
  have hX := answers_sound (src "< p>") []
  have hc := check_sound hX (p := 1) (n := 12) (by decide +kernel)
  exact empty_name hX XTs (s := [(6, 0)]) (i := 0) (c := 32) (Δ := [])
    (reached "ddooo" (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (.inl ((isWs_iff 32).mp (by decide))) hc.1 hc.2

/-- `raw_unterminated`: `<b><script>a`. -/
theorem ex_raw : syntaxCode (src "<b><script>a") (answers (src "<b><script>a") []) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<b><script>a") []
  have hsz : (src "<b><script>a").size = 12 := by decide +kernel
  refine (raw_unterminated hX none (i := 3) (s := [(21, 3), (16, 3), (15, 3), (25, 0), (21, 0), (16, 0), (6, 0)])
    (j := 11) (t := .seq (.lit [60, 47] false) (.seq (.backref 0) (.lit [62] false)))
    (Δ := [(0, src "script" |>.toList), (0, [98])]) (name := src "script" |>.toList)
    (reached "ddooodooddooodoooooooooooooooooooddddooddooododoooooo" (by decide +kernel)) (by omega)
    (by decide +kernel) (fun m hm => ?_)).2 (check_sound hX (by decide +kernel)).2
  cases hh : litAt (src "<b><script>a") false ([60, 47] ++ (src "script" |>.toList) ++ [62]) m with
  | false => rfl
  | true =>
    have := text_bound (c := 60) (cps := [47] ++ (src "script" |>.toList) ++ [62]) hh
    simp only [List.length_cons, List.length_append, List.length_nil] at this
    omega

/-- `endTag_at_node`, `endTag_error`: `</b>` at the component root. -/
theorem ex_endTag (XTs : Option Ext) : syntaxCode (src "</b>") (answers (src "</b>") []) XTs noDecl =
    some "element_invalid_closing_tag" := by
  have hX := answers_sound (src "</b>") []
  have hc := check_sound hX (p := 1) (n := 13) (by decide +kernel)
  have := endTag_at_node hX (s := [(6, 0)]) (t := 0) (Δ := []) (reached "ddooo" (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact endTag_error hX XTs (t := 0) (L := none) (checkEnd_sound hX hc.1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by simp) hc.2

/-- `endTag_void`: `</br>`. -/
theorem ex_endTag_void (XTs : Option Ext) : syntaxCode (src "</br>") (answers (src "</br>") []) XTs
    noDecl = some "void_element_invalid_content" := by
  have hX := answers_sound (src "</br>") []
  have hc := check_sound hX (p := 1) (n := 13) (by decide +kernel)
  exact endTag_void hX XTs (t := 0) (checkEnd_sound (L := none) hX hc.1 (by decide +kernel)).at
    (by decide +kernel) (by decide +kernel) hc.2

/-- `endTag_unfinished`: `<b></b `, where the `>` is missing. -/
theorem ex_endTag_unfinished : syntaxCode (src "<b></b ") (answers (src "<b></b ") []) none noDecl =
    some "expected_token" := by
  have hX := answers_sound (src "<b></b ") []
  have hc := check_sound hX (p := 7) (n := 13) (by decide +kernel)
  exact endTag_unfinished hX none (t := 3) (checkEnd_sound (L := none) hX hc.1 (by decide +kernel)).at
    (by decide +kernel) (by decide +kernel) hc.2

/-- `endTag_eof`: `<b></`, where the source text ends after the `</` of an end tag. -/
theorem ex_endTag_eof (XTs : Option Ext) : syntaxCode (src "<b></") (answers (src "<b></") []) XTs noDecl =
    some "unexpected_eof" := by
  have hX := answers_sound (src "<b></") []
  have hc := check_sound hX (p := 5) (n := 13) (by decide +kernel)
  exact endTag_eof hX XTs (t := 3) (checkEnd_sound (L := none) hX hc.1 (by decide +kernel)).at
    (by decide +kernel) (by decide +kernel) hc.2

/-- `endTag_name_not_void` is not vacuous: Match reaches the end tag of `<b></b>`, whose name is `b`. -/
theorem ex_endTag_name : ∃ s Δ, Reaches (src "<b></b>") (answers (src "<b></b>") [])
    ((NT.RegularElement, 0) :: s) (.ref NT.EndTag) 3 Δ ∧ Δ.lookup 0 = some [98] :=
  ⟨[(21, 0), (16, 0), (6, 0)], [(0, [98])], reached "ddooodooddooodooooooooooooooooooood" (by decide +kernel), rfl⟩

/-- `code_unique`: `</b>` has one possible code, whatever the order of the rules. -/
theorem ex_unique (XTs : Option Ext) : syntaxCode (src "</b>") (answers (src "</b>") []) XTs noDecl =
    some "element_invalid_closing_tag" := by
  have hX := answers_sound (src "</b>") []
  have hc := check_sound hX (p := 1) (n := 0) (by decide +kernel)
  have hm := mem_fails_iff _ _ hX hc.1
  have h : (((runL (src "</b>") (answers (src "</b>") []) (fuel (src "</b>").size)).2.fails.flatMap
      fun y => (rules (src "</b>") (answers (src "</b>") []) 1).filterMap fun r => r y).all
        (· == "element_invalid_closing_tag")) = true ∧
      ((runL (src "</b>") (answers (src "</b>") []) (fuel (src "</b>").size)).2.fails.flatMap
      fun y => (rules (src "</b>") (answers (src "</b>") []) 1).filterMap fun r => r y) ≠ [] := by
    decide +kernel
  obtain ⟨h1, h2⟩ := h
  have hall : ∀ c, ErrorAt (src "</b>") (answers (src "</b>") []) 1 c → c = "element_invalid_closing_tag" := by
    rintro c ⟨y, hy, r, hr, hcr⟩
    exact eq_of_beq (List.all_eq_true.mp h1 c
      (List.mem_flatMap.mpr ⟨y, (hm y).mpr hy, List.mem_filterMap.mpr ⟨r, hr, hcr⟩⟩))
  obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ h2
  obtain ⟨y, hy, hr⟩ := List.mem_flatMap.mp hcm
  obtain ⟨r, hr, hcr⟩ := List.mem_filterMap.mp hr
  have he : ErrorAt (src "</b>") (answers (src "</b>") []) 1 c := ⟨y, (hm y).mp hy, r, hr, hcr⟩
  have := code_unique hX XTs hc.2.noDecl hc.1 (fun h => absurd h (by decide +kernel)) he
    (fun c' h' => (hall c' h').trans (hall c he).symm)
  rw [hall c he, withRetry_other XTs (by decide) (by decide)] at this
  exact this

/-- `endTag_autoclosed`: `<p><div></div></p>`, where `<div>` closes the `p` below the component root (depth 1). -/
theorem ex_autoclosed (XTs : Option Ext) : syntaxCode (src "<p><div></div></p>")
    (answers (src "<p><div></div></p>") []) XTs noDecl =
      some "element_invalid_closing_tag_autoclosed" := by
  have hX := answers_sound (src "<p><div></div></p>") []
  have hc := check_sound hX (p := 15) (n := 13) (by decide +kernel)
  have he := checkEnd_sound hX (t := 14) (L := some { tag := "p", depth := 1 }) hc.1 (by decide +kernel)
  obtain ⟨y, ⟨es, e, q, Δ, hr, hf, hl⟩, ht⟩ := he.reads
  have hL := (he.only y 14 ⟨es, e, q, Δ, hr, hf, hl⟩ ht).2
  obtain ⟨pre, post, rfl, hpost⟩ := (lastOf_iff es _).mp (hl.symm.trans hL)
  exact endTag_autoclosed hX XTs he hr hf ht hpost (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc.2

end SvelteSyntax.Pkg02Markup01
