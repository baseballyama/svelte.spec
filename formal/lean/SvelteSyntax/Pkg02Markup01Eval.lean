/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: Match on a source text of which only a few
  code points are known (sec-match).

  `evalKnown` computes the result of Match at a position from the code points that are known there
  (`Known`), and answers "unknown" where the result depends on another code point, on the answer of
  an external nonterminal or on the capture environment. `evalKnown_sound` proves that a known
  answer is the result of Match in every source text that agrees with the known code points, for
  all answers of the external nonterminals that respect sec-external-nonterminals-conventions. So a
  statement such as "no alternative of `Element` matches at a `{`" is checked once, by evaluation,
  for every source text.
-/
import SvelteSyntax.Pkg02Markup01Paths

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated

/-- What is known of the source text at an offset: nothing, its code point, or that the source text
    has ended (sec-grammar-notation-semantics). -/
inductive Known where
  | unknown
  | cp (c : Nat)
  | eof
deriving Repr, DecidableEq, Inhabited

/-- `S` agrees with what is known from the position `i` on. -/
def Agrees (S : Array Nat) (i : Nat) (K : Nat → Known) : Prop :=
  ∀ o, match K o with
    | .unknown => True
    | .cp c => S[i + o]? = some c
    | .eof => S[i + o]? = none

/-- What is known when the source text continues with `cs`, and ends there if `last` is true. -/
def knownText (cs : List Nat) (last : Bool) (o : Nat) : Known :=
  match cs[o]? with
  | some c => .cp c
  | none => if last then .eof else .unknown

/-- Step 1 of Match on known code points (sec-match): `none` is unknown, `some none` failure. -/
def litKnown (K : Nat → Known) (ci : Bool) : List Nat → Nat → Option (Option Nat)
  | [], o => some (some o)
  | c :: cs, o =>
    match K o with
    | .unknown => none
    | .eof => some none
    | .cp d => if (if ci then lowerAscii d == lowerAscii c else d == c) then litKnown K ci cs (o + 1)
      else some none

/-- Match on known code points (sec-match): `none` is unknown, `some none` failure and
    `some (some k)` a match that ends at the offset `k`. `E x o` says that the external nonterminal
    `x` is known to fail at the offset `o`. -/
def evalKnown (g : Grammar) (E : External → Nat → Bool) (K : Nat → Known) : Nat → Expr → Nat → Option (Option Nat)
  | 0, _, _ => none
  | n + 1, e, o =>
    match e with
    | .lit cps ci => litKnown K ci cps o
    | .cls neg rs =>
      match K o with
      | .unknown => none
      | .eof => some none
      | .cp c => some (if inRanges c rs != neg then some (o + 1) else none)
    | .any =>
      match K o with
      | .unknown => none
      | .eof => some none
      | .cp _ => some (some (o + 1))
    | .ext x => if E x o || (K o = .eof && !External.mayBeEmpty x) then some none else none
    | .backref _ => none
    | .ref k =>
      match g.rules[k]? with
      | some b => evalKnown g E K n b o
      | none => none
    | .capture _ e => evalKnown g E K n e o
    | .seq a b =>
      match evalKnown g E K n a o with
      | some (some k) => evalKnown g E K n b k
      | r => r
    | .choice a b =>
      match evalKnown g E K n a o with
      | some none => evalKnown g E K n b o
      | r => r
    | .opt e =>
      match evalKnown g E K n e o with
      | some none => some (some o)
      | r => r
    | .star e =>
      match evalKnown g E K n e o with
      | some none => some (some o)
      | some (some k) => evalKnown g E K n (.star e) k
      | none => none
    | .plus e => evalKnown g E K n (.seq e (.star e)) o
    | .and e => (evalKnown g E K n e o).map fun r => r.map fun _ => o
    | .not e => (evalKnown g E K n e o).map fun r => if r.isSome then none else some o

/-- The meaning of an answer of `evalKnown`: Match fails, or matches up to the offset `k`. -/
def Result (g : Grammar) (S : Array Nat) (X : Ext) (i : Nat) (e : Expr) (o : Nat) (Γ : Env) :
    Option Nat → Prop
  | none => Match g S X e (i + o) Γ none
  | some k => ∃ Δ, Match g S X e (i + o) Γ (some (i + k, Δ))

theorem litKnown_sound {S : Array Nat} {i : Nat} {K : Nat → Known} (hK : Agrees S i K) {ci : Bool} :
    ∀ (cps : List Nat) (o : Nat) (r : Option Nat), litKnown K ci cps o = some r →
      litAt S ci cps (i + o) = r.isSome ∧ ∀ k, r = some k → k = o + cps.length := by
  intro cps
  induction cps with
  | nil => intro o r h; simp only [litKnown, Option.some.injEq] at h; subst h; simp [litAt]
  | cons c cs ih =>
    intro o r h
    have ho := hK o
    simp only [litKnown] at h
    cases hk : K o with
    | unknown => simp [hk] at h
    | eof =>
      simp only [hk, Option.some.injEq] at h ho
      subst h; simp [litAt, ho]
    | cp d =>
      simp only [hk] at h ho
      generalize hd : (if ci = true then lowerAscii d == lowerAscii c else d == c) = b at h
      cases b with
      | true =>
        simp only [ite_true] at h
        obtain ⟨h1, h2⟩ := ih _ _ h
        refine ⟨?_, fun k hr => by rw [h2 k hr]; simp only [List.length_cons]; omega⟩
        simp only [litAt, ho]
        rw [Nat.add_assoc, h1, hd, Bool.true_and]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨?_, by simp⟩
        simp only [litAt, ho]
        rw [hd, Bool.false_and]; rfl

/-- **The known answers of `evalKnown` are those of Match** (sec-match): in every source text that
    agrees with the known code points, for all answers of the external nonterminals that respect
    sec-external-nonterminals-conventions, in every environment. -/
theorem evalKnown_sound {g : Grammar} {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    {i : Nat} {K : Nat → Known} (hK : Agrees S i K) {E : External → Nat → Bool}
    (hE : ∀ x o, E x o = true → X x (i + o) = none) :
    ∀ (n : Nat) (e : Expr) (o : Nat) (Γ : Env) (r : Option Nat),
      evalKnown g E K n e o = some r → Result g S X i e o Γ r := by
  intro n
  induction n with
  | zero => intro e o Γ r h; cases h
  | succ n ih =>
    intro e o Γ r h
    cases e with
    | lit cps ci =>
      obtain ⟨h1, h2⟩ := litKnown_sound hK _ _ _ (by simpa only [evalKnown] using h)
      have hm := @Match.lit g S X cps ci (i + o) Γ
      cases r with
      | none =>
        have : litStep S cps ci (i + o) = none := by simp [litStep, h1]
        rw [this] at hm; exact hm
      | some k =>
        have : litStep S cps ci (i + o) = some (i + k) := by
          rw [h2 k rfl]; simp [litStep, h1, Nat.add_assoc]
        rw [this] at hm; exact ⟨Γ, hm⟩
    | cls neg rs =>
      have ho := hK o
      have hm := @Match.cls g S X neg rs (i + o) Γ
      simp only [evalKnown] at h
      cases hk : K o with
      | unknown => simp [hk] at h
      | eof =>
        simp only [hk, Option.some.injEq] at h ho
        subst h
        simpa [Result, clsStep, ho] using hm
      | cp c =>
        simp only [hk, Option.some.injEq] at h ho
        subst h
        by_cases hc : (inRanges c rs != neg) = true
        · simp only [clsStep, ho, hc, ite_true] at hm ⊢
          exact ⟨Γ, by simpa [Nat.add_assoc] using hm⟩
        · simp only [clsStep, ho, hc] at hm ⊢
          simpa [Result] using hm
    | any =>
      have ho := hK o
      have hm := @Match.any g S X (i + o) Γ
      simp only [evalKnown] at h
      cases hk : K o with
      | unknown => simp [hk] at h
      | eof =>
        simp only [hk, Option.some.injEq] at h ho
        subst h
        have : ¬ i + o < S.size := by
          intro hlt; rw [Array.getElem?_eq_getElem hlt] at ho; cases ho
        simpa [Result, anyStep, this] using hm
      | cp c =>
        simp only [hk, Option.some.injEq] at h ho
        subst h
        have : i + o < S.size := (Array.getElem?_eq_some_iff.mp ho).1
        simp only [anyStep, this, ite_true] at hm
        exact ⟨Γ, by simpa [Nat.add_assoc] using hm⟩
    | ext x =>
      have ho := hK o
      simp only [evalKnown] at h
      split at h
      · rename_i hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        simp only [Option.some.injEq] at h
        subst h
        have hm := @Match.ext g S X x (i + o) Γ
        rcases hc with hc | hc
        · rw [hE x o hc] at hm; exact hm
        rw [hc.1] at ho
        simp only at ho
        cases hx : X x (i + o) with
        | none => simpa [Result, hx] using hm
        | some j =>
          exfalso
          obtain ⟨h1, h2, h3⟩ := hX _ _ _ hx
          have : S.size ≤ i + o := by
            by_cases hlt : i + o < S.size
            · rw [Array.getElem?_eq_getElem hlt] at ho; cases ho
            · omega
          have := h3 (by omega)
          rw [hc.2] at this; cases this
      · cases h
    | backref x => simp [evalKnown] at h
    | ref k =>
      simp only [evalKnown] at h
      cases hb : g.rules[k]? with
      | none => simp [hb] at h
      | some b =>
        simp only [hb] at h
        have hr := ih _ _ Γ _ h
        cases r with
        | none => exact .ref hb hr
        | some k => obtain ⟨Δ, hr⟩ := hr; exact ⟨Γ, .ref hb hr⟩
    | capture x e =>
      simp only [evalKnown] at h
      have hr := ih _ _ Γ _ h
      cases r with
      | none => exact .capture hr
      | some k => obtain ⟨Δ, hr⟩ := hr; exact ⟨_, .capture hr⟩
    | seq a b =>
      simp only [evalKnown] at h
      cases ha : evalKnown g E K n a o with
      | none => simp [ha] at h
      | some ra =>
        have hr := ih _ _ Γ _ ha
        cases ra with
        | none =>
          simp only [ha, Option.some.injEq] at h
          subst h; exact .seqFail hr
        | some k =>
          simp only [ha] at h
          obtain ⟨Δ, hr⟩ := hr
          have hr2 := ih _ _ Δ _ h
          cases r with
          | none => exact .seqOk hr hr2
          | some k2 => obtain ⟨Δ2, hr2⟩ := hr2; exact ⟨_, .seqOk hr hr2⟩
    | choice a b =>
      simp only [evalKnown] at h
      cases ha : evalKnown g E K n a o with
      | none => simp [ha] at h
      | some ra =>
        have hr := ih _ _ Γ _ ha
        cases ra with
        | some k =>
          simp only [ha, Option.some.injEq] at h
          subst h
          obtain ⟨Δ, hr⟩ := hr; exact ⟨_, .choiceOk hr⟩
        | none =>
          simp only [ha] at h
          have hr2 := ih _ _ Γ _ h
          cases r with
          | none => exact .choiceNext hr hr2
          | some k2 => obtain ⟨Δ2, hr2⟩ := hr2; exact ⟨_, .choiceNext hr hr2⟩
    | opt a =>
      simp only [evalKnown] at h
      cases ha : evalKnown g E K n a o with
      | none => simp [ha] at h
      | some ra =>
        have hr := ih _ _ Γ _ ha
        cases ra with
        | some k =>
          simp only [ha, Option.some.injEq] at h
          subst h
          obtain ⟨Δ, hr⟩ := hr; exact ⟨_, .optOk hr⟩
        | none =>
          simp only [ha, Option.some.injEq] at h
          subst h
          exact ⟨_, .optNone hr⟩
    | star a =>
      simp only [evalKnown] at h
      cases ha : evalKnown g E K n a o with
      | none => simp [ha] at h
      | some ra =>
        have hr := ih _ _ Γ _ ha
        cases ra with
        | none =>
          simp only [ha, Option.some.injEq] at h
          subst h
          exact ⟨_, .starDone hr⟩
        | some k =>
          simp only [ha] at h
          obtain ⟨Δ, hr⟩ := hr
          have hr2 := ih _ _ Δ _ h
          cases r with
          | none => exact .starStep hr hr2
          | some k2 => obtain ⟨Δ2, hr2⟩ := hr2; exact ⟨_, .starStep hr hr2⟩
    | plus a =>
      simp only [evalKnown] at h
      have hr := ih _ _ Γ _ h
      cases r with
      | none => exact .plus hr
      | some k => obtain ⟨Δ, hr⟩ := hr; exact ⟨_, .plus hr⟩
    | and a =>
      simp only [evalKnown] at h
      cases ha : evalKnown g E K n a o with
      | none => simp [ha] at h
      | some ra =>
        have hr := ih _ _ Γ _ ha
        simp only [ha, Option.map_some, Option.some.injEq] at h
        subst h
        cases ra with
        | none => exact .and hr
        | some k => obtain ⟨Δ, hr⟩ := hr; exact ⟨_, .and hr⟩
    | not a =>
      simp only [evalKnown] at h
      cases ha : evalKnown g E K n a o with
      | none => simp [ha] at h
      | some ra =>
        have hr := ih _ _ Γ _ ha
        simp only [ha, Option.map_some, Option.some.injEq] at h
        subst h
        cases ra with
        | none => exact ⟨Γ, by simpa using (Match.not (g := g) (S := S) (X := X) hr)⟩
        | some k => obtain ⟨Δ, hr⟩ := hr; simpa [Result] using (Match.not (g := g) (S := S) (X := X) hr)

/-- `evalKnown_sound` for the grammar of the specification at a position whose next code points are
    `cs`: an expression that fails on `cs` fails there. -/
theorem fails_of_text {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {i : Nat}
    {cs : List Nat} (hcs : ∀ o c, cs[o]? = some c → S[i + o]? = some c) {e : Expr} (n : Nat)
    (h : evalKnown grammar (fun _ _ => false) (knownText cs false) n e 0 = some none) (Γ : Env) :
    Match grammar S X e i Γ none := by
  have hK : Agrees S i (knownText cs false) := by
    intro o
    unfold knownText
    cases ho : cs[o]? with
    | none => trivial
    | some c => exact hcs o c ho
  exact evalKnown_sound hX hK (by simp) n e 0 Γ none h

/-- `fails_of_text` where the external nonterminals of `E` are known to fail. -/
theorem fails_of_text_ext {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {i : Nat}
    {cs : List Nat} (hcs : ∀ o c, cs[o]? = some c → S[i + o]? = some c) {e : Expr}
    (E : External → Nat → Bool) (hE : ∀ x o, E x o = true → X x (i + o) = none) (n : Nat)
    (h : evalKnown grammar E (knownText cs false) n e 0 = some none) (Γ : Env) :
    Match grammar S X e i Γ none := by
  have hK : Agrees S i (knownText cs false) := by
    intro o
    unfold knownText
    cases ho : cs[o]? with
    | none => trivial
    | some c => exact hcs o c ho
  exact evalKnown_sound hX hK hE n e 0 Γ none h

/-- As `fails_of_text`, where the source text ends after `cs`. -/
theorem fails_of_end {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {i : Nat}
    {cs : List Nat} (hcs : ∀ o c, cs[o]? = some c → S[i + o]? = some c) (he : i + cs.length = S.size)
    {e : Expr} (n : Nat)
    (h : evalKnown grammar (fun _ _ => false) (knownText cs true) n e 0 = some none) (Γ : Env) :
    Match grammar S X e i Γ none := by
  have hK : Agrees S i (knownText cs true) := by
    intro o
    unfold knownText
    cases ho : cs[o]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp ho
      simp only [ite_true]
      exact Array.getElem?_eq_none (by omega)
    | some c => exact hcs o c ho
  exact evalKnown_sound hX hK (by simp) n e 0 Γ none h

/-- What a single code point says of the text. -/
theorem text_one {S : Array Nat} {i c : Nat} (h : S[i]? = some c) :
    ∀ o d, [c][o]? = some d → S[i + o]? = some d := by
  intro o d ho
  match o with
  | 0 => simpa using (by simpa using ho : c = d) ▸ h
  | o + 1 => simp at ho

/-- What two code points say of the text. -/
theorem text_two {S : Array Nat} {i c d : Nat} (h : S[i]? = some c) (h' : S[i + 1]? = some d) :
    ∀ o e, [c, d][o]? = some e → S[i + o]? = some e := by
  intro o e ho
  match o with
  | 0 => simpa using (by simpa using ho : c = e) ▸ h
  | 1 => simpa using (by simpa using ho : d = e) ▸ h'
  | o + 2 => simp at ho

end SvelteSyntax.Pkg02Markup01
