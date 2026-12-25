/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: the hypotheses of the theorems of
  `Pkg15Components01Theorems` hold for concrete source texts (sec-component-elements-syntax), and
  the theorems give the codes of these texts.

  The external nonterminals are those of the small language of `Pkg09ControlFlow01Examples`, with the
  uppercase ASCII letters.
-/
import SvelteSyntax.Pkg15Components01Theorems
import SvelteSyntax.Pkg09ControlFlow01Examples

namespace SvelteSyntax.Pkg15Components01.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
  SvelteSyntax.Pkg09ControlFlow01.Examples

variable {S : Array Nat} {i j k n a t : Nat} {Γ : Env}

/-- The external nonterminals of the small language with uppercase letters. -/
def cmX (S : Array Nat) : Ext
  | .unicodeUppercaseLetter, i => oneOf S (fun c => 65 ≤ c && c ≤ 90) i
  | x, i => exX S x i

theorem cm_other {x : External} (h : x ≠ .unicodeUppercaseLetter) (i : Nat) : cmX S x i = exX S x i := by
  cases x <;> first | rfl | exact absurd rfl h

/-- `Answers` holds for the small language. -/
theorem cmA (S : Array Nat) : Answers S (cmX S) := by
  refine ⟨fun x i j h => ?_, fun i j h => ?_⟩
  · by_cases hx : x = .unicodeUppercaseLetter
    · subst hx
      obtain ⟨rfl, c, hc, -⟩ := oneOf_some h
      exact ⟨by omega, (Array.getElem?_eq_some_iff.mp hc).1, by omega⟩
    · rw [cm_other hx] at h; exact (exA S).sound _ _ _ h
  · rw [cm_other (by decide)] at h; cases h

/-- `Letters` holds for the small language. -/
theorem exL (S : Array Nat) : Letters S (exX S) := by
  refine ⟨fun q e h => absurd (show none = some e from h) (by simp), fun q e h => ?_, fun q e h => ?_⟩
  · obtain ⟨rfl, c, hc, hf⟩ := oneOf_some h
    refine ⟨rfl, c, hc, ?_, fun _ => hf⟩
    exact (isWs_ascii (by simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf; omega) (.inl hf)).1
  · obtain ⟨rfl, c, hc, hf⟩ := oneOf_some h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc] at hf
    refine ⟨rfl, c, hc, ?_, fun _ => hf⟩
    refine (isWs_ascii ?_ (by rcases hf with h | h | h <;> simp [h])).1
    rcases hf with h | h | h
    · simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · omega
    · omega

theorem cmL (S : Array Nat) : Letters S (cmX S) := by
  refine ⟨fun q e h => ?_, (exL S).start, (exL S).part⟩
  obtain ⟨rfl, c, hc, hf⟩ := oneOf_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  refine ⟨rfl, c, hc, ?_, fun _ => hf⟩
  simp only [isNameEnd, isWs, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

/-- Match, computed (sec-grammar-notation-semantics). -/
theorem cmMatch {e : Expr} {r : Option (Nat × Env)}
    (h : ((interp grammar S (cmX S) 60 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some r) :
    Match grammar S (cmX S) e i Γ r := by
  cases hi : interp grammar S (cmX S) 60 e i Γ with
  | none => rw [hi] at h; cases h
  | some r' =>
    rw [hi] at h
    cases r' with
    | none => cases h; exact interp_sound_match hi
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- The farthest failure of a start tag, computed: no path of Match in it fails after the position
    of the run. -/
theorem start_far {X : Ext} {q : Nat} (h : (traceL grammar S X 60 (.ref NT.StartTag) n (Γ, none) [] false {}).1.isSome = true ∧
    (traceL grammar S X 60 (.ref NT.StartTag) n (Γ, none) [] false {}).2.pos ≤ q) :
    ∀ fs p ex, Fails S X (.ref NT.StartTag) n Γ [] fs p ex → p ≤ q := by
  intro fs p ex hf
  rcases ht : traceL grammar S X 60 (.ref NT.StartTag) n (Γ, none) [] false {} with ⟨r, f⟩
  rw [ht] at h
  cases r with
  | none => cases h.1
  | some r =>
    have := (traceL_step _ _ _ _ _ _ _ _ ht (fun _ => rfl)).2.2.1 _ _ _ hf
    have h2 := h.2
    simp only at h2
    rcases this with h | ⟨h, -⟩ <;> omega

theorem start_quiet {q : Nat} (h : (traceL grammar S (cmX S) 60 (.ref NT.StartTag) n (Γ, none) [] false {}).1.isSome = true ∧
    (traceL grammar S (cmX S) 60 (.ref NT.StartTag) n (Γ, none) [] false {}).2.pos ≤ q) (hq : q < S.size) (hqt : q ≤ t)
    (hn : n ≤ S.size) : Quiet S (cmX S) exD t (.ref NT.StartTag) n Γ := by
  intro fs p ex hf
  have h1 := start_far h _ _ _ hf
  exact ⟨by omega, .inl (by omega), (startTag_fails (cmA S) hn hf).2.2⟩

def codeOf (s : String) : Option String := (syntaxErrorCmp (src s) (cmX (src s)) none exD).map (·.code)

/-- component.syntax: `<F/ >` -/
example : codeOf "<F/ >" = some "expected_token" :=
  slash_code_ts (slash_code (S := src "<F/ >") (j := 0) (n := 2) (k := 2) (m := 3) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (by decide)
    (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel))
    (start_far (by decide +kernel)) (by decide) (by decide))

/-- component.syntax: `<F a / >`, with an attribute -/
example : codeOf "<F a / >" = some "expected_token" :=
  slash_code_ts (slash_code (S := src "<F a / >") (j := 0) (n := 2) (k := 5) (m := 3) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (by decide)
    (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel))
    (start_far (by decide +kernel)) (by decide) (by decide))

/-- component.syntax: `<F /` -/
example : codeOf "<F /" = some "expected_token" :=
  slash_code_ts (slash_eof_code (S := src "<F /") (j := 0) (n := 2) (k := 3) (m := 3) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (by decide)
    (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (by decide) (by decide))

/-- component.syntax: `<F` and `<F a` -/
example : codeOf "<F" = some "unexpected_eof" :=
  start_eof_code (S := src "<F") (j := 0) (n := 2) (m := 2) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (by decide)
    (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel))
example : codeOf "<F a" = some "unexpected_eof" :=
  start_eof_code (S := src "<F a") (j := 0) (n := 2) (m := 3) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (by decide)
    (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel))

/-- A component with a name of one or more code points and no attributes is open after its start
    tag, at the root. -/
theorem openF {s : String} {m : Nat} {t : Nat} (h : (src s)[0]? = some 60 ∧
      ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.ComponentRawTextStart) 0 []).map fun r => r.map fun p => (p.1, p.2.1)) = some none ∧
      ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.RegularElementComponentName) 1 []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (m, [])) ∧
      ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.ElementName) 1 []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (n, [])) ∧
      ((interp grammar (src s) (cmX (src s)) 60 (.ref NT.StartTag) n [(0, slice (src s) 1 n)]).map fun r => r.map fun p => (p.1, p.2.1)) =
        some (some (a, [(0, slice (src s) 1 n)])) ∧
      ((traceL grammar (src s) (cmX (src s)) 60 (.ref NT.StartTag) n ([(0, slice (src s) 1 n)], none) [] false {}).1.isSome = true ∧
        (traceL grammar (src s) (cmX (src s)) 60 (.ref NT.StartTag) n ([(0, slice (src s) 1 n)], none) [] false {}).2.pos ≤ a) ∧
      (src s)[a]? = some 62 ∧ a ≤ t ∧ n ≤ a) :
    OpenComponent (src s) (cmX (src s)) exD t [] (slice (src s) 1 n) (a + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha := (Array.getElem?_eq_some_iff.mp h7).1
  exact ⟨_, _, _, 0, m, n, a, .root, cmMatch h2, h1, cmMatch h3, cmMatch h4, rfl, cmMatch h5,
    start_quiet h6 ha h8 (by omega), h7, rfl⟩

/-- An end tag of a source text. -/
theorem endS {s : String} {w : List Nat} {g : Nat} (h : (src s)[t]? = some 60 ∧ (src s)[t + 1]? = some 47 ∧
    litAt (src s) false w (t + 2) = true ∧ w.all (fun c => !isNameEnd c) = true ∧
    skipWsFrom (src s) (src s).size (t + 2 + w.length) = g ∧ (src s)[g]? = some 62) : EndTagAt (src s) t w g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, by simpa using h4, runOf h5, h6⟩

/-- component.syntax.end-tag: `<F></f>`, another case -/
example : codeOf "<F></f>" = some "element_invalid_closing_tag" :=
  component_end_tag_other (t := 3) (g := 6) (w' := [102]) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel)) .here
    (endS (by decide +kernel)) (by decide +kernel) (by decide) (by decide)

/-- component.syntax.end-tag: `<F.a></F.b>`, another dotted part -/
example : codeOf "<F.a></F.b>" = some "element_invalid_closing_tag" :=
  component_end_tag_far (t := 5) (g := 10) (w' := [70, 46, 98]) (d := 46) (cmA _) (cmL _) (openF (n := 4) (a := 4) (m := 5) (by and_intros <;> decide +kernel)) .here
    (endS (by decide +kernel)) (by decide +kernel) (by decide) (.inl rfl) (by decide)

/-- component.syntax.end-tag: `<F></Fa >`, where the name of the start tag is a prefix -/
example : codeOf "<F></Fa >" = some "element_invalid_closing_tag" :=
  component_end_tag_far (t := 3) (g := 8) (w' := [70, 97]) (d := 70) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel)) .here
    (endS (by decide +kernel)) (by decide +kernel) (by decide) (.inr (.inl (by decide))) (by decide)

/-- component.syntax.end-tag, the code of a void element: `<F></br>` -/
example : codeOf "<F></br>" = some "void_element_invalid_content" :=
  (component_end_tag (t := 3) (g := 7) (w' := [98, 114]) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel)) .here
    (endS (by decide +kernel)) (by decide +kernel)).1 (by decide)

/-- A malformed end tag: `<F></F a>` -/
example : codeOf "<F></F a>" = some "expected_token" :=
  slash_code_ts (component_end_tag_malformed (t := 3) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel)) .here
    (by decide) (by decide) (by decide) (by decide +kernel) (cmMatch (by decide +kernel)))

/-- `<b>` in `<F><b></G>` is open at the end tag. -/
theorem leftB {s : String} {Q : Expr → Nat → Env → Prop} (hs : s = "<F><b></F>" ∨ s = "<F><b></G>") (w : List Nat)
    (hw : w = [70])
    (hq : Q (.ref NT.StartTag) 5 ((0, slice (src s) 4 5) :: [(0, w)])) :
    Left (src s) (cmX (src s)) Q 6 .tagged [(0, w)] 3 := by
  subst hw
  rcases hs with rfl | rfl
  · exact .regular (L' := .plain) (p₁ := 3) (n := 5) (a := 5) trivial .refl ⟨by decide, by decide +kernel, .plain (cmMatch (by decide +kernel)), rfl,
      cmMatch (by decide +kernel), cmMatch (by decide +kernel), hq, by decide⟩ (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) .here
  · exact .regular (L' := .plain) (p₁ := 3) (n := 5) (a := 5) trivial .refl ⟨by decide, by decide +kernel, .plain (cmMatch (by decide +kernel)), rfl,
      cmMatch (by decide +kernel), cmMatch (by decide +kernel), hq, by decide⟩ (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) .here

/-- component.syntax.no-implicit-close: `<F><b></G>`, with a regular element left open in the component -/
example : codeOf "<F><b></G>" = some "element_invalid_closing_tag" :=
  component_end_tag_far (t := 6) (g := 9) (w' := [71]) (d := 71) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel))
    (leftB (.inr rfl) _ (by decide +kernel) (start_quiet (q := 5) (by decide +kernel) (by decide) (by decide) (by decide)))
    (endS (by decide +kernel)) (by decide +kernel) (by decide) (.inr (.inl (by decide))) (by decide)

/-- component.syntax.no-implicit-close, "Conversely": `<F><b></F>` is a component element. -/
example : Match grammar (src "<F><b></F>") (cmX (src "<F><b></F>")) (.ref NT.Node) 0 [] (some (10, [])) :=
  (component_closes (t := 6) (g := 9) (n := 2) (a := 2) (cmA _) (cmL _)
    (begin_of (k := 3) (Γ₁ := []) (cmL _) (by decide) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)))
    (cmMatch (by decide +kernel)) (by decide) (leftB (.inl rfl) _ (by decide +kernel) trivial) (endS (by decide +kernel))).2

/-- component.syntax.unclosed: `<F>` -/
example : codeOf "<F>" = some "block_unclosed" :=
  component_unclosed (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel)) .nil

/-- component.syntax.end-tag in a block: `{#key a}</G>` -/
example : (syntaxErrorCmp (src "{#key a}</G>") (exX (src "{#key a}</G>")) none exD).map (·.code) =
    some "element_invalid_closing_tag" := by
  obtain ⟨Γ, j₀, h⟩ := openedAt (s := "{#key a}</G>") (t := 8) 6 .key (by decide +kernel)
  exact end_tag_in_block (t := 8) (g := 11) (w' := [71]) (exA _) (exL _) h rfl .here
    (endS (by decide +kernel)) (by decide) (by decide)

/-- component.syntax: `<F a=>` is rejected (`component_rejected`): the start tag is followed neither by
    `/>` nor by `>`. -/
example : ∃ e, syntaxErrorCmp (src "<F ==>") (cmX (src "<F ==>")) none exD = some e :=
  component_rejected (t := 0) (j := 0) (k := 3) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (Nat.le_refl _) (by decide)
    (cmMatch (by decide +kernel)) fun e h => by
      cases h.det (cmMatch (r := none) (by decide +kernel))

/-! ## Whole nodes, blocks and enclosing elements -/

/-- No declaration is rejected in a source text, computed. -/
def noDecl (S : Array Nat) : Bool := (List.range (S.size + 1)).all fun d => (Int.declFailCodeInt S (cmX S) exD d).isNone

/-- `cmMatch` with more fuel. -/
theorem nodeMatch {e : Expr} {i : Nat} {r : Option (Nat × Env)}
    (h : ((interp grammar S (cmX S) 120 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some r) :
    Match grammar S (cmX S) e i Γ r := by
  cases hi : interp grammar S (cmX S) 120 e i Γ with
  | none => rw [hi] at h; cases h
  | some r' =>
    rw [hi] at h
    cases r' with
    | none => cases h; exact interp_sound_match hi
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- The failures of a piece, computed: none is after the position of the run. -/
theorem piece_far {e : Expr} {i q : Nat} (hd : noDecl S = true) (hi : i ≤ S.size)
    (h : (traceL grammar S (cmX S) 120 e i (Γ, none) [] false {}).1.isSome = true ∧
      (traceL grammar S (cmX S) 120 e i (Γ, none) [] false {}).2.pos ≤ q) :
    ∀ fs p ex, Fails S (cmX S) e i Γ [] fs p ex → p ≤ q ∧ DeclOk S (cmX S) exD ex := by
  intro fs p ex hf
  refine ⟨?_, ?_⟩
  · rcases ht : traceL grammar S (cmX S) 120 e i (Γ, none) [] false {} with ⟨r, f⟩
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
    have hb := Chain.bound (cmA S).sound hc hi
    cases ht with
    | ext _ =>
      have := List.all_eq_true.mp hd d (List.mem_range.mpr (by omega))
      simpa using this

theorem piece_quiet {e : Expr} {i q : Nat} (hd : noDecl S = true) (hi : i ≤ S.size)
    (h : (traceL grammar S (cmX S) 120 e i (Γ, none) [] false {}).1.isSome = true ∧
      (traceL grammar S (cmX S) 120 e i (Γ, none) [] false {}).2.pos ≤ q) (hq : q < S.size) (hqt : q ≤ t) :
    Quiet S (cmX S) exD t e i Γ := by
  intro fs p ex hf
  obtain ⟨h1, h2⟩ := piece_far hd hi h _ _ _ hf
  exact ⟨by omega, .inl (by omega), h2⟩

/-- component.syntax.end-tag: `<F>a<b>x</b></f>`, after whole nodes -/
example : codeOf "<F>a<b>x</b></f>" = some "element_invalid_closing_tag" :=
  component_end_tag_other (t := 12) (g := 15) (w' := [102]) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel))
    (.item (p' := 4) (nodeMatch (by decide +kernel)) (piece_quiet (q := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide))
      (.item (p' := 12) (nodeMatch (by decide +kernel)) (piece_quiet (q := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)) .here))
    (endS (by decide +kernel)) (by decide +kernel) (by decide) (by decide)

/-- component.syntax.unclosed: `<F><F>x</F>`, after the end tag of another component of the same name -/
example : codeOf "<F><F>x</F>" = some "block_unclosed" :=
  component_unclosed (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel))
    (.node (p' := 11) (nodeMatch (by decide +kernel)) (piece_quiet (q := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)) .nil)

/-- component.syntax.unclosed: `<F><b>x</b>{#key a}`, in a block in the component -/
example : codeOf "<F><b>x</b>{#key a}" = some "block_unclosed" :=
  component_unclosed_block (p := 11) (q := 19) (cmA _) (cmL _) (openF (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel))
    (.node (a' := 11) (nodeMatch (by decide +kernel)) (piece_quiet (q := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)) .nil)
    .key (cmMatch (by decide +kernel))
    (fun fs p ex h => by
      obtain ⟨h1, h2⟩ := piece_far (q := 18) (by decide +kernel) (by decide) (by decide +kernel) fs p ex h
      exact ⟨by omega, h2⟩) .nil

/-- The literals of which one is at the beginning of what an expression matches. -/
def lits : Expr → List (List Nat)
  | .lit cs false => [cs]
  | .choice a b => lits a ++ lits b
  | .seq a _ => lits a
  | _ => [[]]

theorem lits_some {e : Expr} : ∀ {i : Nat} {Γ : Env} {p : Nat × Env}, Match grammar S (cmX S) e i Γ (some p) →
    ∃ w ∈ lits e, litAt S false w i = true := by
  have h0 : ∀ i, ∃ w ∈ [([] : List Nat)], litAt S false w i = true := fun i => ⟨[], List.mem_singleton.mpr rfl, rfl⟩
  induction e with
  | lit cs ci =>
    intro i Γ p h
    cases ci with
    | true => exact h0 i
    | false => exact ⟨cs, List.mem_singleton.mpr rfl, (lit_some h).1⟩
  | seq a b iha _ =>
    intro i Γ p h
    obtain ⟨_, _, h1, -⟩ := seq_some h
    exact iha h1
  | choice a b iha ihb =>
    intro i Γ p h
    cases h with
    | choiceOk h => obtain ⟨w, h1, h2⟩ := iha h; exact ⟨w, List.mem_append_left _ h1, h2⟩
    | choiceNext _ h => obtain ⟨w, h1, h2⟩ := ihb h; exact ⟨w, List.mem_append_right _ h1, h2⟩
  | _ => intro i Γ p _; exact h0 i

/-- The names of the start tags that a nonterminal `RegularElementClosedBy...` matches. -/
def closers (k : Nat) : List (List Nat) :=
  match grammar.rules[k]? with
  | some (.seq (.lit [60] false) e) => lits e
  | _ => []

/-- No start tag closes an element with the name `w`, computed. -/
theorem notClosed {w : String} (h : ((List.range S.size).all fun t => (List.range S.size).all fun q =>
      !(S[t]? == some 60 && decide (t < q) && startTagName S t == w) || S[q]? != some 60 ||
        closedByNTs.all fun k => (closers k).all fun v => !litAt S false v (q + 1)) = true) :
    ¬ ClosedByStart S (cmX S) w := by
  rintro ⟨t, q, k, Γ, r, h1, h2, h3, h4, h5⟩
  have hk : (closedByNTs.all fun k => match grammar.rules[k]? with
      | some (.seq (.lit [60] false) _) => true
      | _ => false) = true := by decide +kernel
  have hk := List.all_eq_true.mp hk k (List.contains_iff_mem.mp h4)
  split at hk
  · rename_i e he
    obtain ⟨-, Γ', h6⟩ := ref_some he h5
    obtain ⟨q', Γ₂, h7, h8⟩ := seq_some h6
    obtain ⟨h9, rfl, -⟩ := lit1_some h7
    obtain ⟨v, hv, hl⟩ := lits_some h8
    have hq := (Array.getElem?_eq_some_iff.mp h9).1
    have h10 := List.all_eq_true.mp (List.all_eq_true.mp h t (List.mem_range.mpr (by omega))) q (List.mem_range.mpr hq)
    simp only [h1, h2, h3, h9, beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, bne_self_eq_false] at h10
    have hc : closers k = lits e := by unfold closers; rw [he]; rfl
    have h11 := List.all_eq_true.mp (List.all_eq_true.mp h10 k (List.contains_iff_mem.mp h4)) v (hc ▸ hv)
    rw [hl] at h11; cases h11
  · cases hk

/-- component.syntax.no-implicit-close: `<p><F></p>`, the end tag of an enclosing `p`, which a start tag
    may close but does not here. -/
example : codeOf "<p><F></p>" = some "element_invalid_closing_tag" :=
  component_end_tag_open (t := 6) (g := 9) (w := [70]) (w' := [112]) (c := 6) (cmA _) (cmL _)
    ⟨.fam 2, 3, 3, 3, 6, 5, 5, .element (j := 0) (n := 2) (a := 2) .root (cmMatch (by decide +kernel)) (by decide) (by decide +kernel)
        (.fam (cmMatch (by decide +kernel)) (cmMatch (r := some (3, [])) (by decide +kernel)))
        (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (start_quiet (q := 2) (by decide +kernel) (by decide) (by decide) (by decide)) (by decide),
      cmMatch (by decide +kernel), by decide, cmMatch (by decide +kernel), cmMatch (by decide +kernel), by decide +kernel,
      cmMatch (by decide +kernel), start_quiet (q := 5) (by decide +kernel) (by decide) (by decide) (by decide), by decide, rfl⟩
    .here (endS (by decide +kernel)) (by decide) (by decide) (notClosed (by decide +kernel))

/-- component.syntax.no-implicit-close: `<F><G></F>`, the end tag of an enclosing component -/
example : codeOf "<F><G></F>" = some "element_invalid_closing_tag" :=
  have o := openF (s := "<F><G></F>") (t := 6) (n := 2) (a := 2) (m := 3) (by and_intros <;> decide +kernel)
  component_end_tag_component (t := 6) (g := 9) (w := [71]) (c := 6) (cmA _) (cmL _)
    ⟨.tagged, 3, 3, 3, 6, 5, 5, (o.at_ (cmL _)).1, trivial, by decide, cmMatch (by decide +kernel), cmMatch (by decide +kernel), by decide +kernel,
      cmMatch (by decide +kernel), start_quiet (q := 5) (by decide +kernel) (by decide) (by decide) (by decide), by decide, rfl⟩
    .here o (endS (by decide +kernel)) (by decide +kernel)

/-- component.syntax: `<F/ >` in a component whose script is not TypeScript -/
example : (syntaxErrorCmp (src "<F/ >") (cmX (src "<F/ >")) (some (cmX (src "<F/ >"))) exD).map (·.code) = some "expected_token" :=
  slash_code_js (t := 2) (j := 0) (cmA _) (cmL _)
    (slash_code (S := src "<F/ >") (j := 0) (n := 2) (k := 2) (m := 3) (Γ₁ := []) (cmA _) (cmL _) .root (cmMatch (by decide +kernel)) (by decide)
      (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel))
      (start_far (by decide +kernel)) (by decide) (by decide))
    .root (cmMatch (by decide +kernel)) (by decide) (by decide) (cmMatch (r := some (3, [])) (by decide +kernel))
    (fun _ => slash_no_match (n := 2) (k := 2) (cmL _) (cmMatch (by decide +kernel)) (cmMatch (by decide +kernel)) (by decide) (by decide))

end SvelteSyntax.Pkg15Components01.Examples
