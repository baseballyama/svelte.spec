/-
  Annex D.4 (SvelteSyntax), work package 91-annex-b-legacy-01: Match on a partly known source text.

  `known` is an interpreter of Match on a source text of which only a part is known; `known_sound`
  says that a result that it finds is the result of Match on every source text with that part. It
  decides the alternatives of the grammar that do not depend on the unknown part.
  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg00Front01
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Pkg91AnnexBLegacy01

open SvelteSyntax SvelteCore Generated Build Pkg00Front01

section
variable {S : Array Nat} {X : Ext}

theorem mt_lit_some {cps : List Nat} {i : Nat} (Γ : Env) (h : litAt S false cps i = true) :
    MatchT grammar S X (.lit cps false) i Γ (some (i + cps.length, Γ, [])) := by
  have := MatchT.lit (g := grammar) (S := S) (X := X) (cps := cps) (ci := false) (i := i) (Γ := Γ)
  simpa [litStep, h] using this

theorem mt_lit_none {cps : List Nat} {i : Nat} (Γ : Env) (h : litAt S false cps i = false) :
    MatchT grammar S X (.lit cps false) i Γ none := by
  have := MatchT.lit (g := grammar) (S := S) (X := X) (cps := cps) (ci := false) (i := i) (Γ := Γ)
  simpa [litStep, h] using this

theorem litAt_one {c i : Nat} : litAt S false [c] i = true ↔ S[i]? = some c := by
  unfold litAt
  split
  · rename_i d hd; simp [hd, litAt]
  · rename_i hd; simp [hd]

theorem litAt_head {c i : Nat} {cs : List Nat} (h : S[i]? ≠ some c) :
    litAt S false (c :: cs) i = false := by
  unfold litAt
  split
  · rename_i d hd
    have : d ≠ c := fun e => h (by rw [hd, e])
    simp [this]
  · rfl

/-- `_` matches exactly the longest run of white space, with no node. -/
theorem mt_ws {i j : Nat} (Γ : Env) (h : WsRun S i j) :
    MatchT grammar S X (.ref NT.OptionalWhiteSpace) i Γ (some (j, Γ, [])) := by
  obtain ⟨j', hj', hm⟩ := star_run (S := S) (X := X) i Γ
  obtain rfl := hj'.unique h
  obtain ⟨r, hr, hs⟩ := hm.toMatchT
  have hnil : ∀ {i Γ} {r : Option (Nat × Env × Forest)},
      MatchT grammar S X (.star (.cls false wsRanges)) i Γ r → ∀ p, r = some p → p.2.2 = [] := by
    intro i Γ r h
    generalize he : Expr.star (.cls false wsRanges) = e at h
    induction h with
    | starDone => intro p hp; cases hp; rfl
    | @starStep e i Γ j Γ₁ ts r h1 h2 _ ih =>
      cases he
      intro p hp
      cases r with
      | none => cases hp
      | some q =>
        cases hp
        have := ih rfl q rfl
        have hts : ts = [] := by
          generalize hq : some (j, Γ₁, ts) = q' at h1
          cases h1
          cases hc : clsStep S false wsRanges i with
          | none => rw [hc] at hq; cases hq
          | some k => rw [hc] at hq; cases hq; rfl
        simp [this, hts]
    | _ => cases he
  match r, hs with
  | some (a, b, ts), hs =>
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have := hnil hr _ rfl
    simp only at this; subst this
    have := MatchT.ref (g := grammar) (n := NT.OptionalWhiteSpace) (b := rule0) optional_rule hr
    simpa [Grammar.node, show grammar.hidden NT.OptionalWhiteSpace = true by decide +kernel] using this

/-- A production with a visible name, applied: the result carries one node. -/
theorem mt_ref {n : Nat} {b : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (hb : grammar.rules[n]? = some b) (hv : grammar.hidden n = false)
    (h : MatchT grammar S X b i Γ r) :
    MatchT grammar S X (.ref n) i Γ (r.map fun p => (p.1, Γ, [.node n i p.1 p.2.2])) := by
  have := MatchT.ref (g := grammar) hb h
  simpa [Grammar.node, hv] using this

/-- A match of a nonterminal leaves the environment as it is (sec-match step 3). -/
theorem ref_env {n i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (h : MatchT grammar S X (.ref n) i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → Γ' = Γ := by
  generalize he : Expr.ref n = e at h
  cases h with
  | @ref n b i Γ r _ _ =>
    intro j Γ' ts hq
    cases r with
    | none => cases hq
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
      exact hq.2.1.symm
  | _ => cases he

end

/-! ## Match on a partly known source text -/

/-- What is known of a source text from a position on: the first code points, whether the source
    text ends after them, and some answers of the external nonterminals (`some none`: it fails),
    all at offsets from the position. -/
structure Known where
  cps : List Nat
  ends : Bool
  ext : External → Nat → Option (Option Nat)

/-- The code point at an offset: `none` when it is not known, `some none` at the end. -/
def Known.at? (K : Known) (o : Nat) : Option (Option Nat) :=
  if o < K.cps.length then some K.cps[o]?
  else if o = K.cps.length ∧ K.ends then some none else none

/-- The source text `S` and the external nonterminals `X` agree with `K` from the position `b`. -/
structure Agrees (K : Known) (S : Array Nat) (X : Ext) (b : Nat) : Prop where
  cps : ∀ o c, K.at? o = some c → S[b + o]? = c
  ext : ∀ x o r, K.ext x o = some r → X x (b + o) = r.map (b + ·)

/-- A literal on a partly known source text (sec-match step 1). -/
def litKnown (K : Known) (ci : Bool) : List Nat → Nat → Option Bool
  | [], _ => some true
  | c :: cs, o =>
    match K.at? o with
    | none => none
    | some none => some false
    | some (some d) =>
      if (if ci then lowerAscii d == lowerAscii c else d == c) then litKnown K ci cs (o + 1) else some false

/-- The repetition `e*` on a partly known source text (sec-match step 10). -/
def starKnown (step : Nat → Option (Option Nat)) : Nat → Nat → Option (Option Nat)
  | 0, _ => none
  | n + 1, o =>
    match step o with
    | none => none
    | some none => some (some o)
    | some (some o') => starKnown step n o'

/-- Match on a partly known source text (sec-match): `none` when the result depends on what is not
    known (or the fuel does not suffice), `some none` for a failure, `some (some o)` for a match
    that ends at the offset `o`. -/
def known (g : Grammar) (K : Known) : Nat → Expr → Nat → Option (Option Nat)
  | 0, _, _ => none
  | n + 1, e, o =>
    match e with
    | .lit cps ci => (litKnown K ci cps o).map fun b => if b then some (o + cps.length) else none
    | .cls neg rs => (K.at? o).map fun
      | some c => if inRanges c rs != neg then some (o + 1) else none
      | none => none
    | .any => (K.at? o).map fun
      | some _ => some (o + 1)
      | none => none
    | .ext x => K.ext x o
    | .backref _ => none
    | .ref k => match g.rules[k]? with
      | none => none
      | some b => known g K n b o
    | .capture _ e => known g K n e o
    | .seq a b => match known g K n a o with
      | none => none
      | some none => some none
      | some (some o') => known g K n b o'
    | .choice a b => match known g K n a o with
      | none => none
      | some none => known g K n b o
      | some (some o') => some (some o')
    | .opt e => match known g K n e o with
      | none => none
      | some none => some (some o)
      | some (some o') => some (some o')
    | .star e => starKnown (known g K n e) n o
    | .plus e => known g K n (.seq e (.star e)) o
    | .and e => (known g K n e o).map fun r => r.map fun _ => o
    | .not e => (known g K n e o).map fun r => if r.isSome then none else some o

section
variable {g : Grammar} {K : Known} {S : Array Nat} {X : Ext} {b : Nat}

theorem litKnown_sound (h : Agrees K S X b) (ci : Bool) : ∀ (cps : List Nat) (o : Nat) (r : Bool),
    litKnown K ci cps o = some r → litAt S ci cps (b + o) = r
  | [], o, r, hr => by simp only [litKnown, Option.some.injEq] at hr; simp [litAt, hr]
  | c :: cs, o, r, hr => by
    simp only [litKnown] at hr
    split at hr
    · cases hr
    · rename_i hk
      cases hr
      simp [litAt, h.cps _ _ hk]
    · rename_i d hk
      have hd := h.cps _ _ hk
      simp only [litAt, hd]
      generalize (if ci = true then lowerAscii d == lowerAscii c else d == c) = q at hr ⊢
      cases q with
      | false => simpa using hr
      | true =>
        have := litKnown_sound h ci cs (o + 1) r (by simpa using hr)
        rw [show b + (o + 1) = b + o + 1 by omega] at this
        simpa using this

/-- `r'` is a result of Match that ends where `r` says, from the position `b`. -/
def Ends (b : Nat) (r : Option Nat) (r' : Option (Nat × Env × Forest)) : Prop :=
  r'.map (·.1) = r.map (b + ·)

theorem ends_none {r' : Option (Nat × Env × Forest)} (h : Ends b none r') : r' = none := by
  simpa [Ends] using h

theorem ends_some {o : Nat} {r' : Option (Nat × Env × Forest)} (h : Ends b (some o) r') :
    ∃ Γ ts, r' = some (b + o, Γ, ts) := by
  match r', h with
  | some (a, Γ, ts), h =>
    simp only [Ends, Option.map_some, Option.some.injEq] at h
    exact ⟨Γ, ts, by rw [h]⟩

theorem starKnown_sound {e : Expr} {step : Nat → Option (Option Nat)}
    (hs : ∀ o r, step o = some r → ∀ Γ, ∃ r', MatchT g S X e (b + o) Γ r' ∧ Ends b r r') :
    ∀ (n o : Nat) (r : Option Nat), starKnown step n o = some r → ∀ Γ, ∃ r',
      MatchT g S X (.star e) (b + o) Γ r' ∧ Ends b r r'
  | 0, _, _, h => by cases h
  | n + 1, o, r, h => by
    intro Γ
    simp only [starKnown] at h
    split at h
    · cases h
    · rename_i hst
      cases h
      obtain ⟨r', hm, he⟩ := hs _ _ hst Γ
      rw [ends_none he] at hm
      exact ⟨_, .starDone hm, rfl⟩
    · rename_i o' hst
      obtain ⟨r', hm, he⟩ := hs _ _ hst Γ
      obtain ⟨Γ₁, ts, rfl⟩ := ends_some he
      obtain ⟨r'', hm', he'⟩ := starKnown_sound hs n o' r h Γ₁
      refine ⟨_, .starStep hm hm', ?_⟩
      simpa [Ends, Option.map_map, Function.comp_def] using he'

/-- **`known` is Match**: a result on a partly known source text is the result of Match on every
    source text that agrees with what is known, in every environment (sec-match). -/
theorem known_sound (h : Agrees K S X b) : ∀ (n : Nat) (e : Expr) (o : Nat) (r : Option Nat),
    known g K n e o = some r → ∀ Γ, ∃ r', MatchT g S X e (b + o) Γ r' ∧ Ends b r r'
  | 0, _, _, _, hr => by cases hr
  | n + 1, e, o, r, hr => by
    intro Γ
    have ih := known_sound h n
    cases e with
    | lit cps ci =>
      simp only [known, Option.map_eq_some_iff] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      refine ⟨_, .lit, ?_⟩
      simp only [litStep, litKnown_sound h _ _ _ _ hq]
      cases q <;> simp [Ends, Nat.add_assoc]
    | cls neg rs =>
      simp only [known, Option.map_eq_some_iff] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      refine ⟨_, .cls, ?_⟩
      simp only [clsStep, h.cps _ _ hc]
      cases c with
      | none => simp [Ends]
      | some c => simp only []; split <;> simp [Ends, Nat.add_assoc]
    | any =>
      simp only [known, Option.map_eq_some_iff] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      refine ⟨_, .any, ?_⟩
      have := h.cps _ _ hc
      cases c with
      | none =>
        have : ¬ b + o < S.size := by simpa using this
        simp [Ends, anyStep, this]
      | some c =>
        have : b + o < S.size := (Array.getElem?_eq_some_iff.mp this).1
        simp [Ends, anyStep, this, Nat.add_assoc]
    | ext x =>
      refine ⟨_, .ext, ?_⟩
      simp only [known] at hr
      rw [h.ext _ _ _ hr]
      cases r <;> simp [Ends]
    | backref x => cases hr
    | ref k =>
      simp only [known] at hr
      split at hr
      · cases hr
      · rename_i d hd
        obtain ⟨r', hm, he⟩ := ih _ _ _ hr Γ
        refine ⟨_, .ref hd hm, ?_⟩
        simpa [Ends, Option.map_map, Function.comp_def] using he
    | capture x e =>
      obtain ⟨r', hm, he⟩ := ih _ _ _ hr Γ
      refine ⟨_, .capture hm, ?_⟩
      simpa [Ends, Option.map_map, Function.comp_def] using he
    | seq e₁ e₂ =>
      simp only [known] at hr
      split at hr
      · cases hr
      · rename_i h₁
        cases hr
        obtain ⟨r', hm, he⟩ := ih _ _ _ h₁ Γ
        rw [ends_none he] at hm
        exact ⟨_, .seqFail hm, rfl⟩
      · rename_i o' h₁
        obtain ⟨r', hm, he⟩ := ih _ _ _ h₁ Γ
        obtain ⟨Γ₁, ts, rfl⟩ := ends_some he
        obtain ⟨r'', hm', he'⟩ := ih _ _ _ hr Γ₁
        refine ⟨_, .seqOk hm hm', ?_⟩
        simpa [Ends, Option.map_map, Function.comp_def] using he'
    | choice e₁ e₂ =>
      simp only [known] at hr
      split at hr
      · cases hr
      · rename_i h₁
        obtain ⟨r', hm, he⟩ := ih _ _ _ h₁ Γ
        rw [ends_none he] at hm
        obtain ⟨r'', hm', he'⟩ := ih _ _ _ hr Γ
        exact ⟨_, .choiceNext hm hm', he'⟩
      · rename_i o' h₁
        cases hr
        obtain ⟨r', hm, he⟩ := ih _ _ _ h₁ Γ
        obtain ⟨Γ₁, ts, rfl⟩ := ends_some he
        exact ⟨_, .choiceOk hm, he⟩
    | opt e =>
      simp only [known] at hr
      split at hr
      · cases hr
      · rename_i h₁
        cases hr
        obtain ⟨r', hm, he⟩ := ih _ _ _ h₁ Γ
        rw [ends_none he] at hm
        exact ⟨_, .optNone hm, rfl⟩
      · rename_i o' h₁
        cases hr
        obtain ⟨r', hm, he⟩ := ih _ _ _ h₁ Γ
        obtain ⟨Γ₁, ts, rfl⟩ := ends_some he
        exact ⟨_, .optOk hm, he⟩
    | star e => exact starKnown_sound (fun o r hs => ih _ _ _ hs) n o r hr Γ
    | plus e =>
      obtain ⟨r', hm, he⟩ := ih _ _ _ hr Γ
      exact ⟨_, .plus hm, he⟩
    | and e =>
      simp only [known, Option.map_eq_some_iff] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨r', hm, he⟩ := ih _ _ _ hq Γ
      refine ⟨_, .and hm, ?_⟩
      cases q with
      | none => rw [ends_none he]; rfl
      | some o' => obtain ⟨Γ₁, ts, rfl⟩ := ends_some he; rfl
    | not e =>
      simp only [known, Option.map_eq_some_iff] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨r', hm, he⟩ := ih _ _ _ hq Γ
      refine ⟨_, .not hm, ?_⟩
      cases q with
      | none => rw [ends_none he]; rfl
      | some o' => obtain ⟨Γ₁, ts, rfl⟩ := ends_some he; rfl

/-- A failure on the known part is a failure of Match. -/
theorem fails (h : Agrees K S X b) {n o : Nat} {e : Expr} (hr : known g K n e o = some none) (Γ : Env) :
    MatchT g S X e (b + o) Γ none := by
  obtain ⟨r', hm, he⟩ := known_sound h n e o _ hr Γ
  rwa [ends_none he] at hm

/-- A match of a visible nonterminal on the known part is one node. -/
theorem matches_ref (h : Agrees K S X b) {n o o' k : Nat}
    (hr : known grammar K n (.ref k) o = some (some o')) (hv : grammar.hidden k = false) (Γ : Env) :
    ∃ cs, MatchT grammar S X (.ref k) (b + o) Γ (some (b + o', Γ, [.node k (b + o) (b + o') cs])) := by
  obtain ⟨r', hm, he⟩ := known_sound h n _ o _ hr Γ
  obtain ⟨Γ₁, ts, rfl⟩ := ends_some he
  obtain ⟨cs, rfl⟩ := MatchT.ref_forest hm hv rfl
  obtain rfl := ref_env hm rfl
  exact ⟨cs, hm⟩
end

end SvelteSyntax.Pkg91AnnexBLegacy01
