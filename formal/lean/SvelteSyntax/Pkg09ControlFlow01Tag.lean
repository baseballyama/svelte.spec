/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the codes of the failures inside a
  block tag (sec-blocks-syntax-errors), and how the pieces of a block tag fail at the farthest
  position `pm`: a required white space, an expression, a literal.
-/
import SvelteSyntax.Pkg09ControlFlow01Code

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j k pm t u : Nat} {c : String}
  {Γ : Env} {XTs : Option Ext} {ts : Bool} {ex : Expected} {h : Bool} {a b : Expr}
  {r : Option (Nat × Env)}

/-! ## The codes of the failures at `pm` -/

theorem Base.not_mem {f : Nat × Nat} (x : Base pm fs) (hf : okFrame pm f = false) :
    fs.contains f = false := by
  cases hc : fs.contains f with
  | false => rfl
  | true => rw [x f (List.contains_iff_mem.mp hc)] at hf; cases hf

theorem Base.no_ave (x : Base pm fs) : invalidPlacement S ⟨ex, fs⟩ = none := by
  unfold invalidPlacement
  cases hf : fs.find? (fun f => f.1 == NT.AttributeValueExpression) with
  | none => simp only
  | some f =>
    have h1 := List.find?_some hf
    have h2 := x f (List.mem_of_find?_eq_some hf)
    simp only [beq_iff_eq] at h1
    simp [okFrame, h1] at h2

/-- No comment is being read. -/
theorem Base.no_comment {p : Nat} (x : Base pm fs) : inComment p ⟨ex, fs⟩ = false := by
  unfold inComment
  cases fs with
  | nil => rfl
  | cons f fs =>
    have h := x f List.mem_cons_self
    have : (f.1 == NT.Comment) = false := by
      cases hc : (f.1 == NT.Comment) with
      | false => rfl
      | true => rw [beq_iff_eq] at hc; simp [okFrame, hc] at h
    simp [this]

/-- No node is tried at `pm`: every frame of `Node` begins before it. -/
theorem Base.no_unclosed (x : Base pm fs) : unclosed S pm ⟨ex, fs⟩ = none := by
  unfold unclosed
  rw [x.no_comment, show fs.contains (NT.Node, pm) = false from x.not_mem (by simp [okFrame])]
  simp

theorem misplaced_ne (h : ex ≠ .notMatched) : misplaced S pm ⟨ex, fs⟩ = none := by
  unfold misplaced
  have : (ex == Expected.notMatched) = false := by
    cases ex <;> first | rfl | exact absurd rfl h
  simp [this]

/-- Every failure whose stack is `fs` is inside the tag of the nonterminal `k` that begins at `j`
    (sec-blocks-syntax-errors), and the tag is not one with an unknown block name. -/
structure TagCtx (S : Array Nat) (pm k j : Nat) (fs : Stk) : Prop where
  base : Base pm fs
  tag : readTag fs = some (k, j)
  known : blocks.contains k = false ∨ blockNames.any (hasAt S (markerOf S j + 1)) = true ∨
    cpAt S (markerOf S j) ≠ 35

/-- `inTag` of the failures inside the tag. -/
def Inside (S : Array Nat) (pm k j : Nat) : Prop := ∀ ex, inTag S pm ⟨ex, [(k, j)]⟩ = true

theorem TagCtx.inTag (x : TagCtx S pm k j fs) (hi : blockTags.contains k = true) :
    Pkg09ControlFlow01.inTag S pm ⟨ex, fs⟩ = Pkg09ControlFlow01.inTag S pm ⟨ex, [(k, j)]⟩ := by
  have : readTag [(k, j)] = some (k, j) := by
    unfold readTag
    rw [List.find?_cons_of_pos (by simp only [hi, Bool.true_or])]
  unfold Pkg09ControlFlow01.inTag
  simp only [x.tag, this]

theorem TagCtx.push {f : Nat × Nat} (x : TagCtx S pm k j fs) (h1 : okFrame pm f = true)
    (h2 : (blockTags.contains f.1 || contents.contains f.1) = false) : TagCtx S pm k j (f :: fs) := by
  refine ⟨x.base.push h1, ?_, x.known⟩
  have := x.tag
  unfold readTag at this ⊢
  rw [List.find?_cons_of_neg (by simpa using h2)]
  exact this

theorem TagCtx.code (x : TagCtx S pm k j fs) (h : ex ≠ .notMatched) :
    blockCode S X ts pm ⟨ex, fs⟩ = tagStrong S X ts pm ⟨ex, fs⟩ := by
  have h1 : unknownType S ⟨ex, fs⟩ = none := by
    unfold unknownType
    simp only [x.tag]
    rcases x.known with h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [show (cpAt S (markerOf S j) == 35) = false by simpa using h]; simp
  unfold blockCode
  rw [h1, x.base.no_ave, x.base.no_unclosed, misplaced_ne h]
  simp

theorem allowed_at (h1 : blockCode S X ts pm ⟨ex, fs⟩ = none ∨ blockCode S X ts pm ⟨ex, fs⟩ = some c)
    (h2 : DeclOk S X D ex) : Allowed S X D ts pm c fs pm ex := ⟨.inr ⟨rfl, h1⟩, h2⟩

theorem TagCtx.no3 (x : TagCtx S pm k j fs) : fs.contains (NT.IdentifierStart, pm) = false :=
  x.base.not_mem (by simp [okFrame])

/-- The end of a white space run gives no code. -/
theorem TagCtx.cls (x : TagCtx S pm k j fs) (h : fs.head? ≠ some (NT.RequiredWhiteSpace, pm)) :
    Allowed S X D ts pm c fs pm .cls := by
  refine allowed_at (.inl ?_) (declOk_of fun _ h => by cases h)
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  simp [h]

/-- A literal that is not begun gives no code but `expected_token`. -/
theorem TagCtx.lit0 (x : TagCtx S pm k j fs) {cs : List Nat} :
    Allowed S X D ts pm c fs pm (.lit cs 0) := by
  refine allowed_at (.inl ?_) (declOk_of fun _ h => by cases h)
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  simp only [x.no3]
  simp

theorem TagCtx.lit (x : TagCtx S pm k j fs) {cs : List Nat} {m : Nat} (hc : m ≠ 0 → c = "expected_token") :
    Allowed S X D ts pm c fs pm (.lit cs m) := by
  refine allowed_at ?_ (declOk_of fun _ h => by cases h)
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  simp only [x.no3]
  split
  · by_cases hm : m = 0
    · subst hm; exact .inl (by simp)
    · rw [hc hm]; right; simp [hm]
  · exact .inl rfl

theorem tagWeak_lit {cs : List Nat} {m : Nat} (hi : inTag S pm ⟨.lit cs m, fs⟩ = true) :
    Gives S X ts pm "expected_token" fs pm (.lit cs m) :=
  ⟨rfl, .inr ⟨rfl, by unfold tagWeak; simp [hi]⟩⟩

/-- A required white space that is missing. -/
theorem TagCtx.ws (x : TagCtx S pm k j fs) :
    Allowed S X D ts pm "expected_whitespace" fs pm .cls := by
  refine allowed_at ?_ (declOk_of fun _ h => by cases h)
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  split
  · simp only; split <;> simp
  · exact .inl rfl

theorem TagCtx.gives_ws (x : TagCtx S pm k j fs) (hh : fs.head? = some (NT.RequiredWhiteSpace, pm))
    (hi : Pkg09ControlFlow01.inTag S pm ⟨.cls, fs⟩ = true) :
    Gives S X ts pm "expected_whitespace" fs pm .cls := by
  refine ⟨rfl, .inl ?_⟩
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  rw [hi]
  simp [hh]

/-- An external nonterminal that does not match (sec-external-nonterminals). -/
theorem TagCtx.ext (x : TagCtx S pm k j fs) {e : External} {q : Nat} (he : parserExternal e = true)
    (hd : e ≠ .lexicalDeclaration) : Allowed S X D ts pm (extCode S X ts e q) fs pm (.ext e q) := by
  refine allowed_at ?_ (declOk_of fun d h => by cases h; exact hd rfl)
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  split
  · simp [he]
  · exact .inl rfl

theorem TagCtx.gives_ext (x : TagCtx S pm k j fs) {e : External} {q : Nat} (he : parserExternal e = true)
    (hi : Pkg09ControlFlow01.inTag S pm ⟨.ext e q, fs⟩ = true) :
    Gives S X ts pm (extCode S X ts e q) fs pm (.ext e q) := by
  refine ⟨rfl, .inl ?_⟩
  rw [x.code (by simp)]
  unfold tagStrong strongCode
  rw [hi]
  simp [he]

/-! ## The pieces of a block tag at or before `pm` -/

local notation "𝒫" => Allowed S X D ts pm c
local notation "𝒯" => Gives S X ts pm c

theorem neutral_ok {k p : Nat} (h : (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true)
    (hn : (blockTags.contains k || contents.contains k) = false) (x : TagCtx S pm t j fs) :
    TagCtx S pm t j ((k, p) :: fs) := x.push (okFrame_other h) hn

/-- Optional white space that ends at or before `pm`. -/
theorem TagCtx.jws (x : TagCtx S pm k j fs) {i₁ : Nat} (hw : WsRun S i i₁) (hi : i₁ ≤ pm) :
    J S X 𝒫 𝒯 fs (.ref 0) i Γ (some (i₁, Γ)) false := by
  refine Pkg09ControlFlow01.jws hw ?_ (by simp)
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact allowed_low.cls h
  · exact (neutral_ok rfl rfl x).cls (by simp)

/-- Required white space that ends at or before `pm`. -/
theorem TagCtx.jreq (x : TagCtx S pm k j fs) {i₁ : Nat} (hw : WsRun S i i₁) (hlt : i < i₁) (hi : i₁ ≤ pm) :
    J S X 𝒫 𝒯 fs (.ref 1) i Γ (some (i₁, Γ)) false := by
  refine Pkg09ControlFlow01.jreq hw hlt ?_ (by simp)
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact allowed_low.cls h
  · refine (neutral_ok rfl rfl x).cls ?_
    simp; omega

/-- Required white space that is missing at `pm`. -/
theorem TagCtx.jreqNo (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hw : ¬ WsAt S pm)
    (hi : Inside S pm k j) :
    J S X (Allowed S X D ts pm "expected_whitespace") (Gives S X ts pm "expected_whitespace")
      fs (.ref 1) pm Γ none true := by
  have hx := neutral_ok (k := 1) (p := pm) rfl rfl x
  exact Pkg09ControlFlow01.jreqNo hw hx.ws (fun _ => hx.gives_ws rfl ((hx.inTag hk).trans (hi _)))

/-- An external nonterminal of the parser that does not match at `pm`. -/
theorem TagCtx.jext (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) {e : External}
    (he : parserExternal e = true) (hd : e ≠ .lexicalDeclaration) (hn : X e pm = none)
    (hw : ¬ WsAt S pm) (hi : Inside S pm k j) :
    J S X (Allowed S X D ts pm (extCode S X ts e pm)) (Gives S X ts pm (extCode S X ts e pm))
      fs (.ext e) pm Γ none true := by
  have hp : extFailPos S pm = pm := by
    cases hc : S[pm]? with
    | none =>
      have := Array.getElem?_eq_none_iff.mp hc
      simp [extFailPos, Array.extract_eq_empty_of_le (show min S.size S.size ≤ pm by omega)]
    | some c =>
      refine extFail_eq hc ?_
      cases h : isWs c with
      | false => rfl
      | true => exact absurd ⟨c, hc, isWs_iff.mp h⟩ hw
  refine .extNo hn ?_ ?_
  · rw [he, ite_eq_left rfl, hp]; exact x.ext he hd
  · intro _; rw [he, ite_eq_left rfl, hp]; exact x.gives_ext he ((x.inTag hk).trans (hi _))

/-- A literal whose first code point is not at `i`, at or before `pm`. -/
theorem TagCtx.jhead (x : TagCtx S pm k j fs) {d : Nat} {cs : List Nat} (hc : S[i]? ≠ some d)
    (hi : i ≤ pm) (hh : h = true → i = pm ∧ blockTags.contains k = true ∧ Inside S pm k j ∧
      c = "expected_token") :
    J S X 𝒫 𝒯 fs (.lit (d :: cs) false) i Γ none h := by
  refine .litNo (litStep_none (litAt_head hc)) ?_ ?_ <;> rw [litK_zero hc]
  · rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact allowed_low.lit h
    · exact x.lit0
  · intro h
    obtain ⟨rfl, hk, h1, rfl⟩ := hh h
    exact tagWeak_lit ((x.inTag hk).trans (h1 _))

/-- A literal that fails at or before `pm`, in a tag whose code is `expected_token`. -/
theorem TagCtx.jlit (x : TagCtx S pm k j fs) {cs : List Nat} (hl : litAt S false cs i = false)
    (hi : i + litFailAt S cs false i ≤ pm) (hcc : c = "expected_token")
    (hh : h = true → i + litFailAt S cs false i = pm ∧ blockTags.contains k = true ∧ Inside S pm k j) :
    J S X 𝒫 𝒯 fs (.lit cs false) i Γ none h := by
  have hK : litK S fs cs false i = litFailAt S cs false i := by simp [litK, x.base.style]
  refine .litNo (litStep_none hl) ?_ ?_ <;> rw [hK]
  · rcases Nat.lt_or_eq_of_le hi with h | h
    · exact allowed_low.lit h
    · rw [h]; exact x.lit fun _ => hcc
  · intro h
    obtain ⟨h1, hk, h2⟩ := hh h
    rw [h1, hcc]
    exact tagWeak_lit ((x.inTag hk).trans (h2 _))

end SvelteSyntax.Pkg09ControlFlow01
