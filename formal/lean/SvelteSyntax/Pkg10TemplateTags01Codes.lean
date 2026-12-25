/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the codes of the rejection of type
  parameters and of parameter type annotations when [TS] is false (snippet.syntax.type-parameters,
  notation.syntax-error.ts-retry).

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Chains

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.RowsFail
  SvelteSyntax.Full SvelteSyntax.Pkg00Front01

/-- **The source text stops being matchable in the signature of a snippet block**
    (snippet.syntax.type-parameters, sec-grammar-notation-syntax-errors). The match reaches a
    snippet block at `i`, whose opening tag has its signature (the text after the name and white
    space) at `k`; no path of the match fails after `k`, that is, nothing else in the source text
    is matched further; and the paths that fail at `k` are in that snippet block. -/
structure SignatureStop (S : Array Nat) (X : Ext) (i k : Nat) : Prop where
  opening : ∀ Γ, ∃ N, SnippetOpen S X Γ i k N
  reached : ∃ s Δ, Chain grammar S X (.ref goal) 0 [] s (.ref NT.SnippetBlock) i Δ
  farthest : ∀ p y, Fails S X p y → p ≤ k ∧ (p = k → (NT.SnippetBlock, i) ∈ y.stack)

/-- A failure at the signature `k` of a snippet block (sec-grammar-notation-syntax-errors): what was
    expected is the signature, or a terminal of the name or the white space before it; and it is in
    no tag, attribute, text or style sheet. -/
def AtSignature (k : Nat) (y : Failure) : Prop :=
  (y.expected = .ext .snippetParameters k ∨ (∃ x j, y.expected = .ext x j ∧ parserExternal x = false) ∨
    y.expected = .cls ∨ ∃ cs, y.expected = .lit cs 0) ∧
  ∀ f ∈ y.stack, f.1 ∈ [0, 2, 3, 4] ++ around ∧ (f.1 = 2 ∨ f.1 = 3 → f.2 < k)

section
variable {S : Array Nat} {X : Ext}

/-- **What stops the match at the signature** (sec-grammar-notation-syntax-errors): the farthest
    failures are failures at `k`, `@SnippetParameters` is one of them, and the others say nothing
    about the text at `k`. -/
theorem signature_failures (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {i k : Nat}
    (h : SignatureStop S X i k) (hx : X .snippetParameters k = none) :
    StopsAt S X k ∧ (∃ y, Fails S X k y ∧ y.expected = .ext .snippetParameters k) ∧
      ∀ y, Fails S X k y → AtSignature k y := by
  obtain ⟨ho, ⟨s₀, Δ₀, hr⟩, hf⟩ := h
  have hy : ∃ y, Fails S X k y ∧ y.expected = .ext .snippetParameters k := by
    obtain ⟨N, hN⟩ := ho Δ₀
    obtain ⟨-, hc, -⟩ := snippet_ends hX hU hN hx
    refine ⟨{ expected := .ext .snippetParameters k, stack := [(NT.SnippetBlock, i)] ++ s₀ },
      ⟨_, _, _, chain_trans hr hc, ?_⟩, rfl⟩
    have hw : ¬ WsAt S k := by obtain ⟨-, _, _, _, -, -, -, -, h⟩ := hN; exact h.2.2
    have := TermFail.ext (g := grammar) (S := S) (X := X) (stk := [(NT.SnippetBlock, i)] ++ s₀)
      (Δ := Δ₀) (x := .snippetParameters) (q := k) hx
    rwa [show parserExternal .snippetParameters = true from rfl,
      extFailPos_run ⟨Nat.le_refl _, fun m h1 h2 => by omega, hw⟩] at this
  refine ⟨⟨hy.imp fun _ h => h.1, fun q y h => (hf q y h).1⟩, hy, fun y hy => ?_⟩
  obtain ⟨s', rest, hst⟩ := List.append_of_mem ((hf k y hy).2 rfl)
  obtain ⟨t, q, Δ, hc, ht⟩ := hy
  obtain ⟨Γ₁, b, hb, c1, c2⟩ := chain_split hc hst
  obtain ⟨N, hN⟩ := ho Γ₁
  obtain ⟨he, -⟩ := snippet_ends hX hU hN hx
  have he := (he _ _ _ _ (.call hb c2)).1 rest k y.expected
    (by rw [List.append_assoc, List.singleton_append, ← hst]; exact ht)
  have hrest := (frames_reach c1 (by decide)).2
  have hmem : ∀ f ∈ rest, f.1 ∈ [0, 2, 3, 4] ++ around ∧ (f.1 = 2 ∨ f.1 = 3 → f.2 < k) := by
    intro f hf
    have h := hrest f hf
    refine ⟨List.mem_append_right _ h, fun h' => ?_⟩
    rcases h' with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have h87 : (NT.SnippetBlock, i).1 ∈ [0, 2, 3, 4] ++ around ∧
      ((NT.SnippetBlock, i).1 = 2 ∨ (NT.SnippetBlock, i).1 = 3 → (NT.SnippetBlock, i).2 < k) :=
    ⟨show NT.SnippetBlock ∈ _ by decide, fun h => absurd h (show ¬ (_ = 2 ∨ _ = 3) by simp only; decide)⟩
  obtain ⟨h1, h2⟩ := he.2 rfl
  refine ⟨h1, fun f hf => ?_⟩
  rw [hst] at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨h3, h4⟩ := h2 f (List.mem_append_left _ hf)
    refine ⟨?_, h4⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with h | h | h | h | h <;> rw [h] <;> decide
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact h87
    · exact hmem f hf

/-! ## The classifier at the signature -/

theorem backWhile_run (S : Array Nat) (p : Nat → Bool) : ∀ (n i : Nat), i ≤ n →
    backWhile S p n i ≤ i ∧ (0 < backWhile S p n i → p (cpAt S (backWhile S p n i - 1)) = false) := by
  intro n
  induction n with
  | zero => intro i hi; exact ⟨Nat.le_refl _, fun h => by simp only [backWhile] at h; omega⟩
  | succ n ih =>
    intro i hi
    unfold backWhile
    split
    · obtain ⟨h1, h2⟩ := ih (i - 1) (by omega)
      exact ⟨by omega, h2⟩
    · rename_i h
      refine ⟨Nat.le_refl _, fun h' => ?_⟩
      simpa [h'] using h

/-- No tag begins just before `k` when the code points from a white space on up to `k` are none of
    the marks of a tag (sec-blocks-syntax-errors). -/
theorem tagAt_none {S : Array Nat} {a k : Nat} (ha : a < k) (hk : k ≤ S.size)
    (hw : isWs (cpAt S a) = true) (hm : ∀ m, a ≤ m → m < k → mark (cpAt S m) = false)
    (h : mark (cpAt S k) = false) : tagAt S k = none := by
  obtain ⟨h1, h2⟩ := backWhile_run S isAsciiLetter S.size k hk
  have h3 : a < backWhile S isAsciiLetter S.size k := by
    have key : ∀ n i, i ≤ n → a < i → a < backWhile S isAsciiLetter n i := by
      intro n
      induction n with
      | zero => intro i hi ha; omega
      | succ n ih =>
        intro i hi ha
        unfold backWhile
        split
        · rename_i h
          refine ih _ (by omega) ?_
          rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ha) with h' | h'
          · exact h'
          · rw [← h', Bool.and_eq_true] at h
            have h := h.2
            exfalso
            have : ∀ c, isWs c = true → isAsciiLetter c = false := by
              intro c hc
              cases hl : isAsciiLetter c with
              | false => rfl
              | true =>
                have := isWs_of_letter hl
                rw [hc] at this; cases this
            rw [this _ hw] at h; cases h
        · exact ha
    exact key _ _ hk ha
  have h4 := hm (backWhile S isAsciiLetter S.size k - 1) (by omega) (by omega)
  have hs : ∀ c, (c == 35 || c == 58 || c == 47 || c == 64) = mark c := fun _ => rfl
  unfold tagAt
  simp only [hs, h, h4, Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false,
    Option.bind_none]

/-- **No clause of another construct decides a failure at the signature**
    (sec-grammar-notation-syntax-errors). -/
theorem signature_specific {S : Array Nat} {X : Ext} {k : Nat} {y : Failure} (hk : k < S.size)
    (hc : cpAt S k = 60 ∨ cpAt S k = 40) (ht : tagAt S k = none) (hy : AtSignature k y) :
    specificCode S X k y = none := by
  have hfr : ∀ n, n ∉ [0, 2, 3, 4] ++ around → y.stack.find? (·.1 == n) = none := by
    intro n hn
    rw [List.find?_eq_none]
    intro f hf h
    exact hn (beq_iff_eq.mp h ▸ (hy.2 f hf).1)
  have hw : isWs (cpAt S k) = false := by rcases hc with h | h <;> rw [h] <;> decide
  have hns : ¬ k ≥ S.size := by omega
  have e1 := hfr NT.CssNth (by decide)
  have e2 := hfr NT.Css (by decide)
  have e3 := hfr NT.CssValueItem (by decide)
  have e4 := hfr NT.CssIdentifier (by decide)
  have e5 := hfr NT.EndTag (by decide)
  have e6 := hfr NT.StartTagItem (by decide)
  have e7 := hfr NT.Attribute (by decide)
  have e8 := hfr NT.ComponentStaticAttribute (by decide)
  have e9 := hfr NT.CssPseudoArguments (by decide)
  have e10 := hfr NT.CssComplexSelector (by decide)
  have e11 := hfr NT.CssPseudoComplexSelector (by decide)
  have e12 := hfr NT.CssPercentage (by decide)
  have e13 := hfr NT.CssSelectorList (by decide)
  have h62 : (cpAt S k == 62) = false := by rcases hc with h | h <;> rw [h] <;> decide
  have h47 : (cpAt S k == 47) = false := by rcases hc with h | h <;> rw [h] <;> decide
  have x3 : ∀ x j, (Expected.ext x j == .notMatched) = false := fun _ _ => rfl
  have x4 : (Expected.cls == .notMatched) = false := rfl
  have x5 : ∀ cs n, (Expected.lit cs n == .notMatched) = false := fun _ _ => rfl
  obtain ⟨ex, st⟩ := y
  have hex := hy.1
  unfold specificCode
  simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 hex ⊢
  rcases hex with rfl | ⟨x, j, rfl, hx⟩ | rfl | ⟨cs, rfl⟩
  · simp [hns, x3, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, hw, h62, h47, tagCode, ht]
  · cases x <;> first
      | exact absurd hx (by decide)
      | simp [hns, x3, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, hw, h62, h47, tagCode, ht]
  · simp [hns, x4, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, hw, h62, h47, tagCode, ht]
  · simp [hns, x5, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, hw, h62, h47, tagCode, ht]

/-- **The default codes at the signature** (sec-grammar-notation-syntax-errors): the signature gives
    the code of `@SnippetParameters`; the other terminals give `expected_token` or none, and none
    where only a construct that was begun counts (`strong`). -/
theorem signature_default {S : Array Nat} {X : Ext} {ts : Bool} {k : Nat} {y : Failure}
    (hy : AtSignature k y) (strong : Bool) :
    (y.expected = .ext .snippetParameters k ∧
      defaultCode S X ts k strong y = some (extCode S X ts .snippetParameters k)) ∨
    (y.expected ≠ .ext .snippetParameters k ∧ (defaultCode S X ts k strong y = none ∨
      strong = false ∧ defaultCode S X ts k strong y = some "expected_token")) := by
  have hname : ∀ n, n = 2 ∨ n = 3 → ((y.stack.find? (·.1 == n)).map (·.2) == some k) = false := by
    intro n hn
    cases hf : y.stack.find? (·.1 == n) with
    | none => rfl
    | some f =>
      have h1 : f.1 = n := beq_iff_eq.mp (List.find?_some (p := fun g : Nat × Nat => g.1 == n) hf)
      have h2 := (hy.2 f (List.mem_of_find?_eq_some hf)).2 (by rw [h1]; exact hn)
      simp only [Option.map_some]
      exact beq_eq_false_iff_ne.mpr fun e => by cases e; omega
  have h2 := hname NT.Identifier (.inl (by decide))
  have h2' : (y.stack.find? (·.1 == NT.Identifier)).any (·.2 == k) = false := by
    cases hf : y.stack.find? (·.1 == NT.Identifier) with
    | none => rfl
    | some f =>
      rw [hf] at h2
      simp only [Option.any_some]
      exact beq_eq_false_iff_ne.mpr fun e => by simp [e] at h2
  have h1 : ∀ f r, y.stack = f :: r → (f.1 == NT.RequiredWhiteSpace) = false := by
    intro f r hr
    have := (hy.2 f (by rw [hr]; simp)).1
    exact beq_eq_false_iff_ne.mpr fun e => by rw [e] at this; exact absurd this (by decide)
  obtain ⟨ex, st⟩ := y
  have hex := hy.1
  simp only at h2 h2' h1 hex ⊢
  rcases hex with rfl | ⟨x, j, rfl, hx⟩ | rfl | ⟨cs, rfl⟩
  · left
    refine ⟨rfl, ?_⟩
    unfold defaultCode
    simp [h2, parserExternal]
  · right
    refine ⟨fun e => (by cases e; exact absurd hx (by decide)), .inl ?_⟩
    unfold defaultCode
    simp [h2, hx]
  · right
    refine ⟨fun e => (by cases e), .inl ?_⟩
    unfold defaultCode
    cases st with
    | nil => simp
    | cons f r =>
      have h3 := beq_eq_false_iff_ne.mp (h1 f r rfl)
      simp [h2, h3, h2']
  · right
    refine ⟨fun e => (by cases e), ?_⟩
    unfold defaultCode
    cases strong with
    | true => left; simp [h2]
    | false => simp only [h2]; simp; omega

theorem findSome_of {α : Type} {f : α → Option String} {c : String} {l : List α}
    (h : ∀ x ∈ l, f x = none ∨ f x = some c) :
    l.findSome? f = none ∧ (∀ x ∈ l, f x = none) ∨ l.findSome? f = some c := by
  cases hf : l.findSome? f with
  | none => exact .inl ⟨rfl, List.findSome?_eq_none_iff.mp hf⟩
  | some d =>
    obtain ⟨x, hx, hd⟩ := List.exists_of_findSome?_eq_some hf
    rcases h x hx with h | h <;> rw [h] at hd <;> cases hd
    exact .inr rfl

/-- No declaration tag gives a code of its own (sec-externallexicaldeclaration steps 1 and 3,
    sec-grammar-notation-syntax-errors): none of the failures of `@LexicalDeclaration` that the run
    of the source text records has one. -/
def NoDeclCode (S : Array Nat) (X : Ext) (D : DeclOracle) : Prop :=
  Int.declCodeInt S X D (runL S X (fuel S.size)).2.decls = none

/-- `NoDeclCode` holds when no failure of `@LexicalDeclaration` on a path of Match has a code
    (sec-externallexicaldeclaration). -/
theorem noDeclCode_of (hX : ExtSound External.mayBeEmpty S X) {D : DeclOracle}
    (hd : ∀ q, DeclFails grammar S X (.ref goal) 0 [] q → Int.declFailCodeInt S X D q = none) :
    NoDeclCode S X D := by
  unfold NoDeclCode Int.declCodeInt
  rw [List.findSome?_eq_none_iff]
  exact fun q hq => hd q (stops_decls hX hq)

/-- **The code of a text that stops being matchable in the signature of a snippet block**
    (sec-grammar-notation-syntax-errors, snippet.syntax.type-parameters): the code that
    sec-externalsnippetparameters gives for the failure of the signature, when `<` or `(` stands
    there and no declaration tag gives a code. -/
theorem signature_classify (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {i k : Nat}
    {D : DeclOracle} {ts : Bool} (h : SignatureStop S X i k) (hx : X .snippetParameters k = none)
    (hc : S[k]? = some 60 ∨ S[k]? = some 40)
    (hd : NoDeclCode S X D) :
    Int.classifyInt S X ts D (runL S X (fuel S.size)).2 = extCode S X ts .snippetParameters k := by
  obtain ⟨hstop, ⟨y, hy, hye⟩, hall⟩ := signature_failures hX hU h hx
  have hpos := stops_pos hX hstop
  obtain ⟨x₀, hx₀, hxy⟩ := stops_mem hX hstop hy
  have hk : k < S.size := by rcases hc with h | h <;> exact lt_size h
  have hc' : cpAt S k = 60 ∨ cpAt S k = 40 := by
    rcases hc with h | h
    · left; simp [cpAt, h]
    · right; simp [cpAt, h]
  have hsig : ∀ x ∈ (runL S X (fuel S.size)).2.fails, AtSignature k x.fail := by
    intro x hx
    have := kept_fails hx
    rw [hpos] at this
    exact hall _ this
  have htag : tagAt S k = none := by
    obtain ⟨N, hN⟩ := h.opening []
    obtain ⟨-, -, -, a, h1, h2, h3, h4⟩ := snippet_ends hX hU hN hx
    exact tagAt_none h1 (Nat.le_of_lt hk) h3 h4 (by rcases hc' with h | h <;> rw [h] <;> decide)
  have hdecl : Int.declCodeInt S X D (runL S X (fuel S.size)).2.decls = none := hd
  have hcss : cssEof S (runL S X (fuel S.size)).2.toFarthest = none := by
    unfold cssEof
    have : ((runL S X (fuel S.size)).2.toFarthest.fails.any (·.stack.any (·.1 == NT.Css))) = false := by
      rw [List.any_eq_false]
      intro z hz
      simp only [FarthestL.toFarthest, List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [Bool.not_eq_true, List.any_eq_false]
      intro f hf hn
      have := ((hsig x hx).2 f hf).1
      rw [beq_iff_eq.mp hn] at this
      exact absurd this (by decide)
    simp only [this, Bool.not_false, Bool.or_true, ite_true]
  have hcont : ∀ x : Failure, contContext S k x = none := by
    intro x; unfold contContext; rw [htag]
  have hprec : (runL S X (fuel S.size)).2.fails.findSome?
      (fun x => Int.contPrecedence S X (runL S X (fuel S.size)).2.pos x.fail) = none := by
    rw [List.findSome?_eq_none_iff]
    intro x _
    unfold Int.contPrecedence
    rw [hpos, hcont]
  have hspec : (runL S X (fuel S.size)).2.fails.findSome? (fun x =>
      (fixCont S k x.fail (specificCode S X k x.fail)).map (refineAuto S k x)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro x hx
    unfold fixCont
    rw [hcont, signature_specific hk hc' htag (hsig x hx)]
    rfl
  have hstrong : ((runL S X (fuel S.size)).2.fails.map (·.fail)).findSome? (defaultCode S X ts k true) =
      some (extCode S X ts .snippetParameters k) := by
    have h1 : ∀ z ∈ (runL S X (fuel S.size)).2.fails.map (·.fail), defaultCode S X ts k true z = none ∨
        defaultCode S X ts k true z = some (extCode S X ts .snippetParameters k) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rcases signature_default (hsig x hx) true with ⟨-, h⟩ | ⟨-, h | ⟨h, -⟩⟩
      · exact .inr h
      · exact .inl h
      · cases h
    rcases findSome_of h1 with ⟨-, h2⟩ | h2
    · have h3 := h2 _ (List.mem_map.mpr ⟨x₀, hx₀, rfl⟩)
      rcases signature_default (X := X) (ts := ts) (S := S) (hsig x₀ hx₀) true with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h] at h3; cases h3
      · exact absurd (by rw [hxy]; exact hye) h
    · exact h2
  unfold Int.classifyInt
  rw [hdecl, hcss, hprec]
  simp only
  unfold Int.classifyRest
  simp only [hcss]
  have h1 : ∀ fl : FarthestL, fl.toFarthest.pos = fl.pos ∧
    fl.toFarthest.fails = fl.fails.map (·.fail) := fun _ => ⟨rfl, rfl⟩
  simp only [(h1 _).1, (h1 _).2, hpos, hspec, hstrong]

end

end SvelteSyntax.Pkg10TemplateTags01
