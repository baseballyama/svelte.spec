/-
  Annex D.4 (SvelteSyntax), work package 11-bindings-01: whole source texts with a bind directive.

  `Pkg11Bindings01.lean` proves that a bind directive is accepted wherever a start tag tries an
  item. This file proves that whole components with a bind directive are accepted
  (bind.syntax.value, notation.grammar.whole-input): `bind_component` says that the construction of
  the abstract syntax succeeds on `<input bind:... />` and on `<C bind:... />`, for every directive
  that is an item of the start tag, and gives the component whose only node is the element with
  that directive.

  The source text is known only outside the directive. `known` is an interpreter of Match on a
  source text of which only a part is known; `known_sound` says that a result that it finds is the
  result of Match on every source text with that part. It decides the alternatives of the grammar
  that do not depend on the directive.
-/
import SvelteSyntax.Pkg11Bindings01

namespace SvelteSyntax.Pkg11Bindings01

open SvelteSyntax SvelteCore Generated Build Pkg00Front01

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

/-! ## The source text `<tag ... />` -/

/-- The tag names of the theorem: `input` (a regular element, void) and `C` (a component
    element). -/
inductive Tag where
  | input
  | component
deriving DecidableEq

/-- The start of the source text: `<input b` or `<C b`, with the first letter of `bind:`. -/
def Tag.start : Tag → List Nat
  | .input => [60, 105, 110, 112, 117, 116, 32, 98]
  | .component => [60, 67, 32, 98]

/-- What is known of the start of the source text. For `<C ` the answers of the Unicode external
    nonterminals on the letter `C` and on the space after it are known. -/
def Tag.known (t : Tag) : Known where
  cps := t.start
  ends := false
  ext := match t with
    | .input => fun x o => if o = 1 ∧ x = .unicodeUppercaseLetter then some none
        else if o = 1 ∧ x = .unicodeIDStart then some (some 2)
        else if x = .unicodeIDContinue then
          (if 2 ≤ o ∧ o < 6 then some (some (o + 1)) else if o = 6 then some none else none) else none
    | .component => fun x o => if o = 1 ∧ x = .unicodeUppercaseLetter then some (some 2)
        else if o = 2 ∧ x = .unicodeIDContinue then some none else none

/-- The end of the source text: `/>`. -/
def tail : Known where
  cps := [47, 62]
  ends := true
  ext := fun _ _ => none

/-- The position of the directive in the source text. -/
def Tag.item (t : Tag) : Nat := t.start.length - 1

/-- The position of the end of the tag name. -/
def Tag.nameEnd (t : Tag) : Nat := t.start.length - 2

/-- The form of the element (sec-elements-syntax). -/
def Tag.form : Tag → ElementForm
  | .input => .regular
  | .component => .component

/-- The nonterminal of the element (sec-elements-syntax). -/
def Tag.nt : Tag → Nat
  | .input => NT.RegularElement
  | .component => NT.ComponentElement

/-- The tag name. -/
def Tag.name : Tag → String
  | .input => "input"
  | .component => "C"

/-- The fuel for the known part. -/
def F : Nat := 60

section
variable {S : Array Nat} {X : Ext}

/-- The start tag of the element: white space, the item, white space (sec-attributes-syntax). -/
theorem mt_startTag {p i j e : Nat} {Γ : Env} {it : PNode} (hp : WsRun S p i)
    (hi : MatchT grammar S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [it]))) (hw : WsRun S j e)
    (ht : Agrees tail S X e) :
    MatchT grammar S X (.ref NT.StartTag) p Γ (some (e, Γ, [.node NT.StartTag p e [it]])) := by
  have h0 : MatchT grammar S X (.ref NT.StartTagItem) e Γ none :=
    fails (o := 0) (n := F) ht (by decide +kernel) Γ
  have := mt_ref (n := NT.StartTag) (b := rule55) (by decide +kernel) (by decide +kernel)
    (.seqOk (.starStep (.seqOk (mt_ws Γ hp) hi) (.starDone (.seqOk (mt_ws Γ hw) h0))) (mt_ws Γ hw))
  simpa using this

/-- The node of the element. -/
def elementNode (t : Tag) (e : Nat) (ncs : Forest) (it : PNode) : PNode :=
  .node t.nt 0 (e + 2) [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e [it]]

theorem ws_start (t : Tag) (hs : Agrees t.known S X 0) : WsRun S t.nameEnd t.item := by
  have hc : S[t.nameEnd]? = some 32 := by
    have := hs.cps t.nameEnd (some 32) (by cases t <;> decide)
    simpa using this
  have hb : S[t.item]? = some 98 := by
    have := hs.cps t.item (some 98) (by cases t <;> decide)
    simpa using this
  have he : t.item = t.nameEnd + 1 := by cases t <;> decide
  refine ⟨by omega, fun k h1 h2 => ?_, ?_⟩
  · obtain rfl : k = t.nameEnd := by omega
    exact ⟨32, hc, .space⟩
  · rintro ⟨c, h1, h2⟩
    rw [hb] at h1
    cases h1
    exact absurd ((inRanges_iff 98).mpr h2) (by decide)

/-- The element of `<input ... />` and `<C ... />` (sec-elements-syntax). -/
theorem mt_element (t : Tag) {j e : Nat} {Γ : Env} {it : PNode} (hs : Agrees t.known S X 0)
    (hi : ∀ Γ, MatchT grammar S X (.ref NT.StartTagItem) t.item Γ (some (j, Γ, [it])))
    (hw : WsRun S j e) (ht : Agrees tail S X e) :
    ∃ ncs, MatchT grammar S X (.ref NT.Element) 0 Γ
      (some (e + 2, Γ, [.node NT.Element 0 (e + 2) [elementNode t e ncs it]])) := by
  have h14 : MatchT grammar S X (.ref 14) 0 Γ none :=
    fails (o := 0) (n := F) hs (by cases t <;> decide +kernel) Γ
  have h118 : MatchT grammar S X (.ref 118) 0 Γ none :=
    fails (o := 0) (n := F) hs (by cases t <;> decide +kernel) Γ
  have hlt : ∀ Γ, MatchT grammar S X (.lit [60] false) 0 Γ (some (1, Γ, [])) := fun Γ =>
    mt_lit_some Γ (litAt_one.mpr (by simpa using hs.cps 0 (some 60) (by cases t <;> decide)))
  have h47 : S[e]? = some 47 := by simpa using ht.cps 0 (some 47) (by decide)
  have h62 : S[e + 1]? = some 62 := ht.cps 1 (some 62) (by decide)
  obtain ⟨ncs, hn⟩ := matches_ref (o := 1) (o' := t.nameEnd) (n := F) (k := NT.ElementName) hs
    (by cases t <;> decide +kernel) (by decide +kernel) Γ
  simp only [Nat.zero_add] at hn
  have hst := fun Γ => mt_startTag (ws_start t hs) (hi Γ) hw ht
  have hcap := MatchT.capture (x := 0) hn
  refine ⟨ncs, ?_⟩
  cases t with
  | input =>
    have h117 : MatchT grammar S X (.ref 117) 0 Γ none :=
      fails (o := 0) (n := F) hs (by decide +kernel) Γ
    obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hs F
      (.and (.seq (.lit [60] false) (.ref 26))) 0 (some 0) (by decide +kernel) Γ
    have hv' : MatchT grammar S X (.and (.seq (.lit [60] false) (.ref 26))) 0 Γ (some (0, Γ, [])) := by
      generalize hq : Expr.and (.seq (.lit [60] false) (.ref 26)) = q at hv
      cases hv with
      | @and _ _ _ r h => cases hq; cases r with
        | none => cases hve
        | some p => exact .and h
      | _ => cases hq
    have hgt : ∀ Γ, MatchT grammar S X (.seq (.opt (.lit [47] false)) (.lit [62] false)) e Γ
        (some (e + 2, Γ, [])) := fun Γ => by
      simpa using MatchT.seqOk (.optOk (mt_lit_some (X := X) Γ (litAt_one.mpr h47)))
        (mt_lit_some Γ (litAt_one.mpr h62))
    have h25 := mt_ref (n := 25) (b := rule25) (by decide +kernel) (by decide +kernel)
      (.choiceOk (.seqOk hv' (.seqOk (hlt Γ) (.seqOk hcap (.seqOk (hst _) (hgt _))))))
    have := mt_ref (n := NT.Element) (b := rule21) (by decide +kernel) (by decide +kernel)
      (.choiceNext h14 (.choiceNext h118 (.choiceNext h117 h25)))
    simpa [elementNode, Tag.nt] using this
  | component =>
    obtain ⟨r, hv, hve⟩ := known_sound (g := grammar) hs F (.and (.ref 29)) 1 (some 1)
      (by decide +kernel) Γ
    have hv' : MatchT grammar S X (.and (.ref 29)) 1 Γ (some (1, Γ, [])) := by
      generalize hq : Expr.and (.ref 29) = q at hv
      cases hv with
      | @and _ _ _ r h => cases hq; cases r with
        | none => cases hve
        | some p => exact .and h
      | _ => cases hq
    have hgt : litAt S false [47, 62] e = true := by simp [litAt, h47, h62]
    have h117 := mt_ref (n := 117) (b := rule117) (by decide +kernel) (by decide +kernel)
      (.seqOk (hlt Γ) (.seqOk hv' (.seqOk hcap (.seqOk (hst _) (.choiceOk (mt_lit_some _ hgt))))))
    have := mt_ref (n := NT.Element) (b := rule21) (by decide +kernel) (by decide +kernel)
      (.choiceNext h14 (.choiceNext h118 (.choiceOk h117)))
    simpa [elementNode, Tag.nt] using this

/-- The parse tree of the source text (sec-grammar-notation-goal). -/
def rootNode (t : Tag) (e : Nat) (ncs : Forest) (it : PNode) : PNode :=
  .node NT.Component 0 (e + 2) [.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]]

theorem mt_component (t : Tag) {j e : Nat} {it : PNode} (hs : Agrees t.known S X 0)
    (hi : ∀ Γ, MatchT grammar S X (.ref NT.StartTagItem) t.item Γ (some (j, Γ, [it])))
    (hw : WsRun S j e) (ht : Agrees tail S X e) :
    ∃ ncs, MatchT grammar S X (.ref goal) 0 [] (some (e + 2, [], [rootNode t e ncs it])) := by
  obtain ⟨ncs, he⟩ := mt_element (Γ := []) t hs hi hw ht
  have f : ∀ k, (k = 9 ∨ k = 13 ∨ k = 7 ∨ k = 17 ∨ k = 18) →
      MatchT grammar S X (.ref k) 0 [] none := by
    intro k hk
    refine fails (o := 0) (n := F) hs ?_ []
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases t <;> decide +kernel
  have h16 := mt_ref (n := 16) (b := rule16) (by decide +kernel) (by decide +kernel)
    (.choiceNext (f 17 (by simp)) (.choiceNext (f 18 (by simp)) (.choiceOk he)))
  have hend : MatchT grammar S X (.choice (.ref 9) (.choice (.ref 13) (.seq (.not (.ref 7)) (.ref 16))))
      (e + 2) [] none := fails (o := 2) (n := F) ht (by decide +kernel) []
  refine ⟨ncs, ?_⟩
  have := mt_ref (n := goal) (b := rule6) (by decide +kernel) (by decide +kernel)
    (.starStep (.choiceNext (f 9 (by simp)) (.choiceNext (f 13 (by simp))
      (.seqOk (.not (f 7 (by simp))) h16))) (.starDone hend))
  simpa [rootNode, goal] using this
end

/-- The parse forest of the interpreter is that of Match (sec-grammar-notation-goal). -/
theorem parseForest_of {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    {ts : Forest} (h : MatchT grammar S X (.ref goal) 0 [] (some (S.size, [], ts))) :
    parseForest S X = some ts := by
  have hf := interp_fuel S X hX goal_lt (Nat.zero_le _) [] (Nat.le_refl _)
  generalize hI : interp grammar S X (fuel S.size) (.ref goal) 0 [] = I at hf
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hf
  obtain rfl := (interp_sound hI).det h
  simp [parseForest, hI, forestOf]

/-- The element of the abstract syntax. -/
def elementOf (t : Tag) (e : Nat) (d : AttrItem) : Element :=
  { form := t.form, name := t.name, nameSpan := ⟨1, t.nameEnd⟩, attributes := [d], children := [],
    ending := .selfClosing, span := ⟨0, e + 2⟩ }

/-- The component of the abstract syntax. -/
def componentOf (C : Build.Ctx) (t : Tag) (e : Nat) (d : AttrItem) : Component :=
  { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [], options := [],
    fragment := [.element (elementOf t e d)] }

theorem element_regular (C : Build.Ctx) {i j : Nat} {cs : Forest}
    (h : Ok (.node NT.RegularElement i j cs)) :
    element C (.node NT.RegularElement i j cs) h = tagged C (.node NT.RegularElement i j cs) h .regular := by
  rw [element]; rfl

theorem element_component (C : Build.Ctx) {i j : Nat} {cs : Forest}
    (h : Ok (.node NT.ComponentElement i j cs)) :
    element C (.node NT.ComponentElement i j cs) h =
      tagged C (.node NT.ComponentElement i j cs) h .component := by
  rw [element]; rfl

/-- An element that ends with `/>` (sec-self-closing-tags). -/
theorem tagged_selfClosing (C : Build.Ctx) {n i j a b e : Nat} {ncs scs : Forest} (f : ElementForm)
    (h : Ok (.node n i j [.node NT.ElementName a b ncs, .node NT.StartTag b e scs]))
    (hs : Ok (.node NT.StartTag b e scs)) (he : C.startsWith e "/>" = true) :
    tagged C (.node n i j [.node NT.ElementName a b ncs, .node NT.StartTag b e scs]) h f =
      { form := f, name := C.str a b, nameSpan := ⟨a, b⟩,
        attributes := startTag C (.node NT.StartTag b e scs) hs, children := [],
        ending := .selfClosing, span := ⟨i, j⟩ } := by
  rw [tagged]
  exact ite_eq_left he

theorem known_name (t : Tag) {S : Array Nat} {X : Ext} (hs : Agrees t.known S X 0) :
    (S.extract 1 t.nameEnd).toList = (t.start.drop 1).take (t.nameEnd - 1) := by
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList, Array.getElem?_extract, List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < t.nameEnd - 1
  · have h1 := hs.cps (1 + k) t.start[1 + k]? (by
      have : 1 + k < t.known.cps.length := by cases t <;> (simp [Tag.nameEnd, Tag.start] at hk; simp [Tag.known, Tag.start]; omega)
      unfold Known.at?; rw [ite_eq_left this]; rfl)
    have h2 : t.start[1 + k]?.isSome := by
      cases t <;> (simp [Tag.nameEnd, Tag.start] at hk; simp [Tag.start]; omega)
    rw [Nat.zero_add] at h1
    have h3 : 1 + k < S.size := by
      rw [← h1] at h2
      simpa using h2
    have h4 : k < min t.nameEnd S.size - 1 := by omega
    simp [h1, hk, h4]
  · have h4 : ¬ k < min t.nameEnd S.size - 1 := by omega
    simp [hk, h4]

/-- **bind.syntax.value, for whole components** (notation.grammar.whole-input,
    sec-grammar-notation-abstract-syntax): a source text `<input D />` or `<C D />`, with one white
    space code point before the bind directive `D` and any white space after it, is accepted, and
    its abstract syntax is the component whose template is that element with the directive of `D`.
    With `item_unquoted`, `item_quoted` and `item_shorthand` this holds for every directive text,
    every expression and all white space of the production. -/
theorem bind_component (t : Tag) (C : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X)
    {j e : Nat} {d : AttrItem} (hs : Agrees t.known C.S X 0) (hi : ItemAt C X t.item j d)
    (hw : WsRun C.S j e) (h47 : C.S[e]? = some 47) (h62 : C.S[e + 1]? = some 62)
    (hsize : C.S.size = e + 2) :
    construct C X = some (componentOf C t e d) := by
  have ht : Agrees tail C.S X e := by
    refine ⟨fun o c h => ?_, fun x o r h => by cases h⟩
    match o, h with
    | 0, h => cases h; exact h47
    | 1, h => cases h; exact h62
    | 2, h => cases h; simp [hsize]
    | o + 3, h =>
      have h1 : ¬ o + 3 < 2 := by omega
      have h2 : ¬ (o + 3 = 2 ∧ true = true) := by omega
      have h' : (if o + 3 < 2 then some ([47, 62] : List Nat)[o + 3]?
        else if o + 3 = 2 ∧ true = true then some none else none) = some c := h
      rw [ite_eq_right h1, ite_eq_right h2] at h'
      cases h'
  obtain ⟨it, hany, hok, hd⟩ := hi
  obtain ⟨ncs, hc⟩ := mt_component t hs hany hw ht
  have hp := parseForest_of hX (hsize ▸ hc)
  have hroot : Ok (rootNode t e ncs it) :=
    completeL_mem (MatchT.complete reqs_sound hc rfl) _ List.mem_cons_self
  unfold construct
  rw [hp]
  have hbuild : build C [rootNode t e ncs it] = some (component C (rootNode t e ncs it) hroot) := by
    unfold build; exact dite_eq_left hroot
  refine hbuild.trans (congrArg some ?_)
  unfold rootNode at hroot ⊢
  have hnode := child_ok hroot List.mem_cons_self
  have helem := child_ok hnode List.mem_cons_self
  have htag := child_ok helem List.mem_cons_self
  have e1 : node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]) hnode =
      inner C (.node NT.Element 0 (e + 2) [elementNode t e ncs it]) helem := by
    rw [node]; rfl
  have e2 : inner C (.node NT.Element 0 (e + 2) [elementNode t e ncs it]) helem =
      .element (element C (elementNode t e ncs it) htag) := by
    cases t <;> (rw [inner]; rfl)
  have hstag : Ok (.node NT.StartTag t.nameEnd e [it]) :=
    child_ok htag (List.mem_cons_of_mem _ List.mem_cons_self)
  have hit : (∃ i j cs, it = .node NT.StartTagItem i j cs) := by
    obtain ⟨cs, h⟩ := MatchT.ref_forest (hany []) (by decide +kernel) rfl
    cases h; exact ⟨_, _, _, rfl⟩
  have e4 : startTag C (.node NT.StartTag t.nameEnd e [it]) hstag = [d] := by
    obtain ⟨a, b, cs, rfl⟩ := hit
    have : startTag C (.node NT.StartTag t.nameEnd e [.node NT.StartTagItem a b cs]) hstag =
        [attrItem C (.node NT.StartTagItem a b cs) hok].filterMap id := rfl
    rw [this, hd]; rfl
  have h2 : C.startsWith e "/>" = true := by
    have : stringToCps "/>" = [47, 62] := by decide +kernel
    simp [Ctx.startsWith, this, litAt, h47, h62]
  have hname : C.str 1 t.nameEnd = t.name := by
    unfold Ctx.str Ctx.cps
    rw [known_name t hs]
    cases t <;> decide +kernel
  have e5 : element C (elementNode t e ncs it) htag = elementOf t e d := by
    have h5 : ∀ (n : Nat) (h : Ok (.node n 0 (e + 2)
        [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e [it]])),
        tagged C (.node n 0 (e + 2)
          [.node NT.ElementName 1 t.nameEnd ncs, .node NT.StartTag t.nameEnd e [it]]) h t.form =
        elementOf t e d := by
      intro n h
      rw [tagged_selfClosing C _ h hstag h2, hname, e4]; rfl
    cases t with
    | input => exact (element_regular C htag).trans (h5 _ htag)
    | component => exact (element_component C htag).trans (h5 _ htag)
  have e6 : component C (.node NT.Component 0 (e + 2)
      [.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]]) hroot =
      { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [],
        options := [node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]) hnode].filterMap
          fun | .element e => if e.form == .options then some e else none
              | _ => none,
        fragment := [node C (.node NT.Node 0 (e + 2) [.node NT.Element 0 (e + 2) [elementNode t e ncs it]]) hnode].filter
          (!isOptions ·) } := rfl
  rw [e6, e1, e2, e5]
  cases t <;> rfl

end SvelteSyntax.Pkg11Bindings01
