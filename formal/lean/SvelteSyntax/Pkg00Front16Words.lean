/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **the names and texts of the style sheets** of two
  source texts that differ only in the white space of `_` and `__` (notation.tests.whitespace-insignificant,
  sec-style-sheet-abstract-syntax). `wSheet` keeps everything of a style sheet but its positions and the
  white space in an An+B expression (`2n + 1` and `2n+1`, sec-style-sheet-syntax-selectors), which is
  the only text of a style sheet in which the grammar uses `_`; `sheet_w` says that it is the same for both.
-/
import SvelteSyntax.Pkg00Front16Component
import SvelteSyntax.Pkg02Markup02Tree
import SvelteSyntax.Pkg02Markup01Base
import SvelteSyntax.Pkg10TemplateTags01

set_option linter.unusedSimpArgs false

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03 Full
open SvelteSyntax.Pkg02Markup01 (litAt_one)
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_choice inv_seq_some inv_not)

/-- A text without its white space (sec-white-space). -/
def noWs (s : String) : String := String.ofList (s.toList.filter fun c => !isWs c.toNat)

mutual
/-- A simple selector without positions (sec-style-sheet-abstract-syntax). -/
def wSimple : CssSimpleSelector → CssSimpleSelector
  | .nesting _ => .nesting zeroSpan
  | .type n ns _ => .type n ns zeroSpan
  | .id n _ => .id n zeroSpan
  | .class_ n _ => .class_ n zeroSpan
  | .attribute n m v f _ => .attribute n m v f zeroSpan
  | .pseudoClass n a _ => .pseudoClass n (wArgs a) zeroSpan
  | .pseudoElement n a _ => .pseudoElement n (wArgs a) zeroSpan
  | .nth t _ => .nth (noWs t) zeroSpan
  | .percentage t _ => .percentage t zeroSpan
/-- `wSimple` for a compound selector. -/
def wSimples : List CssSimpleSelector → List CssSimpleSelector
  | [] => []
  | s :: ss => wSimple s :: wSimples ss
/-- A relative selector without positions (sec-style-sheet-abstract-syntax). -/
def wRelative : CssRelativeSelector → CssRelativeSelector
  | ⟨c, ss, _⟩ => ⟨c, wSimples ss, zeroSpan⟩
/-- `wRelative` for a list. -/
def wRelatives : List CssRelativeSelector → List CssRelativeSelector
  | [] => []
  | s :: ss => wRelative s :: wRelatives ss
/-- A complex selector without positions (sec-style-sheet-abstract-syntax). -/
def wComplex : CssComplexSelector → CssComplexSelector
  | ⟨rs, _⟩ => ⟨wRelatives rs, zeroSpan⟩
/-- `wComplex` for a list. -/
def wComplexes : List CssComplexSelector → List CssComplexSelector
  | [] => []
  | s :: ss => wComplex s :: wComplexes ss
/-- A selector list without positions (sec-style-sheet-abstract-syntax). -/
def wList : CssSelectorList → CssSelectorList
  | ⟨cs, _⟩ => ⟨wComplexes cs, zeroSpan⟩
/-- The arguments of a pseudo-class or a pseudo-element without positions. -/
def wArgs : Option CssSelectorList → Option CssSelectorList
  | none => none
  | some l => some (wList l)
end

theorem wSimples_map (l : List CssSimpleSelector) : wSimples l = l.map wSimple := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [wSimples, ih]
theorem wComplexes_map (l : List CssComplexSelector) : wComplexes l = l.map wComplex := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [wComplexes, ih]

mutual
/-- An item of a style sheet or of a block without positions (sec-style-sheet-abstract-syntax). -/
def wNode : CssNode → CssNode
  | .rule ⟨l, b, _⟩ => .rule ⟨wList l, wNodes b, zeroSpan⟩
  | .atRule ⟨n, p, b, _⟩ => .atRule ⟨n, p, wBlock b, zeroSpan⟩
  | .declaration ⟨p, v, _⟩ => .declaration ⟨p, v, zeroSpan⟩
/-- `wNode` for a list. -/
def wNodes : List CssNode → List CssNode
  | [] => []
  | s :: ss => wNode s :: wNodes ss
/-- The optional block of an at-rule without positions. -/
def wBlock : Option (List CssNode) → Option (List CssNode)
  | none => none
  | some b => some (wNodes b)
end

theorem wNodes_map (l : List CssNode) : wNodes l = l.map wNode := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [wNodes, ih]

/-- **A style sheet without positions** (sec-style-sheet-abstract-syntax): its rules, at-rules and declarations
    in source order, with every selector, name and value. -/
def wSheet (s : StyleSheet) : StyleSheet := ⟨wNodes s.children, zeroSpan⟩

/-! ## Texts -/

/-- Texts for the same tokens are the same without white space (notation.ws.optional). -/
theorem Real_noWs : ∀ {B : List (Option Nat)} {l : List Nat}, Real l B →
    l.filter (!isWs ·) = (B.filterMap id).filter (!isWs ·)
  | [], _, h => by cases h; rfl
  | some c :: B, _, ⟨l, h, h'⟩ => by
    subst h
    simp only [List.filterMap_cons, id, List.filter_cons, Real_noWs h']
  | none :: B, _, ⟨w, l, h, hw, h'⟩ => by
    subst h
    have : w.filter (!isWs ·) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; simp [hw c hc]
    simp only [List.filterMap_cons, id, List.filter_append, this, List.nil_append, Real_noWs h']

theorem noWs_cps (l : List Nat) : noWs (cpsToString l) = cpsToString (l.filter (!isWs ·)) := by
  unfold noWs cpsToString
  rw [String.toList_ofList, List.filter_map]
  congr 2
  refine List.filter_congr fun c _ => ?_
  simp only [Function.comp]
  split
  · simp [Char.ofNatAux]
  · rename_i h
    have h1 : isWs c = false := by
      rw [Bool.eq_false_iff]
      intro hw
      simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      simp only [Nat.isValidChar] at h; omega
    rw [h1]; decide

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- Corresponding trees have the same text without white space (notation.ws.optional). -/
theorem H.noWs (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) :
    Pkg00Front16.noWs (C₁.textOf t₁) = Pkg00Front16.noWs (C₂.textOf t₂) := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, hi, -⟩ := h
  have r₁ := real_T E.ext₁ d₁ (l := []) (B := []) rfl
  have r₂ := real_T E.ext₂ d₂ (l := []) (B := []) rfl
  rw [hi] at r₁
  rw [List.append_nil] at r₁ r₂
  show Pkg00Front16.noWs (cpsToString (slice C₁.S (hid v₁).start (hid v₁).stop)) =
    Pkg00Front16.noWs (cpsToString (slice C₂.S (hid v₂).start (hid v₂).stop))
  rw [noWs_cps, noWs_cps, hid_start, hid_stop, hid_start, hid_stop, Real_noWs r₁, Real_noWs r₂]

theorem T.head {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) (hlt : t₁.start < t₁.stop) :
    C₁.at? t₁.start = C₂.at? t₂.start := by
  have hl := len_eq h.text h.in₁ h.in₂
  have := congrArg (·[0]?) h.text
  simp only [slice_get] at this
  rwa [ite_eq_left (by omega), ite_eq_left (by omega)] at this

/-- A match of a literal (sec-match step 3). -/
theorem lit_v {S : Array Nat} {X : Ext} {cps : List Nat} {ci : Bool} {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT visible S X (.lit cps ci) i Γ (some (j, Γ', ts))) :
    litAt S ci cps i = true ∧ j = i + cps.length ∧ ts = [] := by
  have := inv_lit h
  unfold litStep at this
  split at this
  · cases this; exact ⟨by assumption, rfl, rfl⟩
  · cases this

/-- The same part of the same text (sec-grammar-notation-semantics). -/
theorem slice_sub {S₁ S₂ : Array Nat} {a₁ b₁ a₂ b₂ : Nat} (h : slice S₁ a₁ b₁ = slice S₂ a₂ b₂) (hb₁ : b₁ ≤ S₁.size)
    (hb₂ : b₂ ≤ S₂.size) (x y : Nat) : slice S₁ (a₁ + x) (b₁ - y) = slice S₂ (a₂ + x) (b₂ - y) := by
  have hl := len_eq h hb₁ hb₂
  apply List.ext_getElem?
  intro k
  rw [slice_get, slice_get]
  by_cases hk : k < b₁ - y - (a₁ + x)
  · have hk' : k < b₂ - y - (a₂ + x) := by omega
    rw [ite_eq_left hk, ite_eq_left hk']
    have := congrArg (·[x + k]?) h
    simp only [slice_get] at this
    rwa [ite_eq_left (by omega), ite_eq_left (by omega), ← Nat.add_assoc, ← Nat.add_assoc] at this
  · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem T.cps {t₁ t₂ : PNode} (h : T C₁.S C₂.S t₁ t₂) : C₁.cps t₁.start t₁.stop = C₂.cps t₂.start t₂.stop := h.text

/-- An ASCII letter (the flags of an attribute selector, sec-style-sheet-syntax-selectors). -/
def isLetter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

/-- One item more for `tailOf`: a code point is added, white space changes nothing, and after a tree there is
    nothing yet. -/
def tailStep (acc : List Nat) : Item → List Nat
  | .char c => acc ++ [c]
  | .ws => acc
  | _ => []

/-- The code points after the last tree of some items, without white space (sec-white-space-syntax). -/
def tailOf (its : List Item) : List Nat := its.foldl tailStep []

theorem foldl_chars (acc l : List Nat) : (l.map Item.char).foldl tailStep acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp only [List.map_cons, List.foldl_cons, tailStep, ih, List.append_assoc, List.singleton_append]

theorem letters_of {a b c d r : List Nat} (ha : ∀ x ∈ a, isWs x = true) (hb : ∀ x ∈ b, isWs x = true)
    (hc : ∀ x ∈ c, isLetter x = true) (hd : ∀ x ∈ d, isWs x = true) :
    ((a ++ (b ++ (c ++ (d ++ 93 :: r)))).dropWhile isWs).takeWhile isLetter = (c ++ [93]).takeWhile isLetter := by
  have nl : ∀ x, isWs x = true → isLetter x = false := by
    intro x hx
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    simp only [isLetter, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have key : ∀ (l r : List Nat), (∀ x ∈ l, isWs x = true) → (l ++ r).dropWhile isWs = r.dropWhile isWs := by
    intro l r h
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.cons_append, List.dropWhile_cons, ite_eq_left (h x (.head _))]
      exact ih fun y hy => h y (.tail _ hy)
  rw [key _ _ ha, key _ _ hb]
  have stop : (d ++ 93 :: r).takeWhile isLetter = [] := by
    cases d with
    | nil => simp [isLetter]
    | cons x d => simp [nl x (hd x (.head _))]
  cases c with
  | nil =>
    rw [List.nil_append, key _ _ hd]
    simp [isWs, isLetter]
  | cons x c =>
    have hx : isWs x = false := by
      cases h : isWs x with
      | false => rfl
      | true => have := nl x h; rw [hc x (.head _)] at this; cases this
    have : ((x :: c) ++ (d ++ 93 :: r)).dropWhile isWs = (x :: c) ++ (d ++ 93 :: r) := by simp [hx]
    rw [this, List.takeWhile_append_of_pos hc, List.takeWhile_append_of_pos hc, stop]
    simp [isLetter]

/-- An optional part (sec-match step 9). -/
theorem inv_opt' {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env} {r} (h : MatchT visible S X (.opt e) i Γ r) :
    (∃ p, MatchT visible S X e i Γ (some p) ∧ r = some p) ∨ (MatchT visible S X e i Γ none ∧ r = some (i, Γ, [])) := by
  generalize he : Expr.opt e = e' at h
  cases h with
  | optOk h => cases he; exact .inl ⟨_, h, rfl⟩
  | optNone h => cases he; exact .inr ⟨h, rfl⟩
  | _ => cases he

/-- The code points that a repetition of a class matches (sec-match step 8). -/
theorem star_mem {S : Array Nat} {X : Ext} {rs : List (Nat × Nat)} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) (he : e = .star (.cls false rs)) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ k, i ≤ k → k < j → ∃ c, S[k]? = some c ∧ inRanges c rs = true := by
  induction h with
  | starDone => intro j _ _ hr k h1 h2; cases hr; omega
  | @starStep _ _ _ _ _ _ r h1 _ _ ih =>
    intro j Γ' ts hr k h2 h3
    cases r with
    | none => cases hr
    | some p =>
      cases he
      cases hr
      have h4 := inv_cls h1
      unfold clsStep at h4
      split at h4
      · rename_i c hc
        split at h4
        · rename_i hin
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
          obtain ⟨h4, -, -⟩ := h4
          subst h4
          rcases Nat.lt_or_eq_of_le h2 with h5 | rfl
          · exact ih rfl rfl k h5 h3
          · exact ⟨c, hc, by simpa using hin⟩
        · cases h4
      · cases h4
  | _ => cases he

section shapes
variable {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
include hX

/-- Whether the value of an attribute selector begins with a quote (sec-style-sheet-syntax-selectors). -/
theorem quote_start {i j : Nat} {cs : Forest} (h : DerT S X (.node NT.CssAttributeSelectorValue i j cs)) :
    i < j ∨ (S[i]? ≠ some 34 ∧ S[i]? ≠ some 39) := by
  obtain ⟨⟨hle, -, b, Γ, Δ, hb, hm⟩, -⟩ := h
  have hb' : grammar.rules[NT.CssAttributeSelectorValue]? = some rule171 := by decide +kernel
  rw [hb'] at hb; cases hb
  have go : ∀ {c k : Nat} {e : Expr} {Γ Γ' : Env} {ts : Forest},
      MatchT visible S X (.seq (.lit [c] false) e) i Γ (some (k, Γ', ts)) → i < k := by
    intro c k e Γ Γ' ts h
    obtain ⟨k, _, _, _, h1, h2, -⟩ := inv_seq_some h
    have h3 := (lit_v h1).2.1
    have h4 := (tiled_of_match visible_hidden hX h2 rfl).le
    simp only [List.length_cons, List.length_nil] at h3; omega
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact .inl (go h1)
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq; exact .inl (go h1)
  right
  obtain ⟨k, _, _, _, h1, -, -⟩ := inv_seq_some hm
  obtain ⟨r, h2, h3⟩ := inv_not h1
  have h4 := inv_cls h2
  unfold clsStep at h4
  constructor <;>
  · intro hc
    rw [hc] at h4
    simp [inRanges] at h4
    subst h4
    simp at h3

/-- A namespace prefix of a type selector is there exactly if it begins with `|`
    (sec-style-sheet-syntax-selectors). -/
theorem ns_start {i j : Nat} {cs : Forest} (h : DerT S X (.node NT.CssTypeSelectorNamespace i j cs)) :
    S[i]? = some 124 ↔ i < j := by
  obtain ⟨⟨hle, -, b, Γ, Δ, hb, hm⟩, -⟩ := h
  have hb' : grammar.rules[NT.CssTypeSelectorNamespace]? = some rule163 := by decide +kernel
  rw [hb'] at hb; cases hb
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq
    obtain ⟨k, _, _, _, h1, h2, -⟩ := inv_seq_some h1
    obtain ⟨h3, h4, -⟩ := lit_v h1
    have h5 := (tiled_of_match visible_hidden hX h2 rfl).le
    simp only [List.length_cons, List.length_nil] at h4
    exact ⟨fun _ => by omega, fun _ => litAt_one.mp h3⟩
  · obtain ⟨r, h2, h3⟩ := inv_not hm
    have h4 := inv_lit h2
    cases r with
    | some => simp at h3
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h3
      refine ⟨fun hc => ?_, fun hc => by omega⟩
      unfold litStep at h4
      rw [ite_eq_left (litAt_one.mpr hc)] at h4
      cases h4

omit hX in
/-- The property is the first part of a declaration, after the `--` of a custom property
    (sec-style-sheet-syntax-rules). -/
theorem decl_first {i j : Nat} {cs : Forest} (h : DerT S X (.node NT.CssDeclaration i j cs)) :
    ∃ a b ds rest, cs = .node NT.CssDeclarationProperty a b ds :: rest := by
  obtain ⟨⟨hle, -, b, Γ, Δ, hb, hm⟩, -⟩ := h
  have hb' : grammar.rules[NT.CssDeclaration]? = some rule139 := by decide +kernel
  rw [hb'] at hb; cases hb
  rcases inv_choice hm with ⟨q, h1, hq⟩ | ⟨-, hm⟩
  · cases hq
    obtain ⟨k, _, _, _, h3, h2, rfl⟩ := inv_seq_some h1
    obtain ⟨-, -, rfl⟩ := lit_v h3
    obtain ⟨k, _, _, _, h4, h5, rfl⟩ := inv_seq_some h2
    obtain ⟨_, _, _, -, rfl, -, -⟩ := visible_ref h4
    exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨k, _, _, _, h1, h2, rfl⟩ := inv_seq_some hm
    obtain ⟨_, _, _, -, rfl, -, -⟩ := visible_ref h1
    exact ⟨_, _, _, _, rfl⟩

/-- The end of the last tree of a forest (sec-grammar-notation-abstract-syntax). -/
def lastStop (d : Nat) : Forest → Nat
  | [] => d
  | t :: ts => lastStop (if isRun t then d else t.stop) ts

/-- **The flags of an attribute selector** (sec-style-sheet-syntax-selectors) are the letters after its last
    tree. -/
theorem flags_eq {i j : Nat} {cs : Forest} (h : DerT S X (.node NT.CssAttributeSelector i j cs)) :
    ((slice S (lastStop i cs) S.size).dropWhile isWs).takeWhile isLetter = (tailOf (items S i j cs)).takeWhile isLetter ∧
    ((∃ r₁ a b d r₂ r₃ r₄, cs = [r₁, .node NT.CssIdentifier a b d, r₂, r₃, r₄] ∧ isRun r₁ ∧ isRun r₂ ∧ isRun r₃ ∧ isRun r₄) ∨
      ∃ r₁ a b d r₂ a' b' d' r₃ a₁ b₁ d₁ r₄ r₅, cs = [r₁, .node NT.CssIdentifier a b d, r₂,
        .node NT.CssAttributeSelectorMatcher a' b' d', r₃, .node NT.CssAttributeSelectorValue a₁ b₁ d₁, r₄, r₅] ∧
        isRun r₁ ∧ isRun r₂ ∧ isRun r₃ ∧ isRun r₄ ∧ isRun r₅) := by
  obtain ⟨⟨hle, hsz, b, Γ, Δ, hb, hm⟩, hDL⟩ := h
  have hb' : grammar.rules[NT.CssAttributeSelector]? = some rule169 := by decide +kernel
  rw [hb'] at hb; cases hb
  obtain ⟨a₀, _, _, _, m0, hm1, rfl⟩ := inv_seq_some hm
  obtain ⟨-, e0, rfl⟩ := lit_v m0
  obtain ⟨a₁, _, _, _, m1, hm2, rfl⟩ := inv_seq_some hm1
  have t1 := tiled_of_match visible_hidden hX m1 rfl
  obtain ⟨_, _, c1, -, rfl, -, -⟩ := visible_ref m1
  obtain ⟨a₂, _, _, _, m2, hm3, rfl⟩ := inv_seq_some hm2
  have t2 := tiled_of_match visible_hidden hX m2 rfl
  obtain ⟨_, _, c2, -, rfl, -, -⟩ := visible_ref m2
  obtain ⟨a₃, _, _, _, m3, hm4, rfl⟩ := inv_seq_some hm3
  have t3 := tiled_of_match visible_hidden hX m3 rfl
  obtain ⟨_, _, c3, -, rfl, -, -⟩ := visible_ref m3
  obtain ⟨a₄, _, _, _, m4, hm5, rfl⟩ := inv_seq_some hm4
  obtain ⟨a₅, _, _, _, m5, hm6, rfl⟩ := inv_seq_some hm5
  have t5 := tiled_of_match visible_hidden hX m5 rfl
  obtain ⟨_, _, c5, -, rfl, -, -⟩ := visible_ref m5
  obtain ⟨a₆, _, _, _, m6, hm7, rfl⟩ := inv_seq_some hm6
  have t6 := tiled_of_match visible_hidden hX m6 rfl
  have hts := Pkg10TemplateTags01.star_cls_forest m6 (.inr (.inl rfl)) _ rfl
  dsimp only at hts
  subst hts
  obtain ⟨a₇, _, _, _, m7, m8, rfl⟩ := inv_seq_some hm7
  have t7 := tiled_of_match visible_hidden hX m7 rfl
  obtain ⟨_, _, c7, -, rfl, -, -⟩ := visible_ref m7
  obtain ⟨l8, e8, rfl⟩ := lit_v m8
  have h93 := litAt_one.mp l8
  replace t2 := t2.le; replace t3 := t3.le; replace t5 := t5.le; replace t6 := t6.le; replace t7 := t7.le
  simp only [List.length_cons, List.length_nil] at e8
  have w7 := run_ws hX (n := 0) (i := a₆) (j := a₇) (cs := c7) (hDL.mem _ (by simp)) (.inl rfl)
  have w5 := run_ws hX (n := 0) (i := a₄) (j := a₅) (cs := c5) (hDL.mem _ (by simp)) (.inl rfl)
  have w3 := run_ws hX (n := 0) (i := a₂) (j := a₃) (cs := c3) (hDL.mem _ (by simp)) (.inl rfl)
  have lt : ∀ x ∈ slice S a₅ a₆, isLetter x = true := by
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    rw [slice_get] at hk
    split at hk
    · obtain ⟨c, hc, h⟩ := star_mem m6 rfl rfl (a₅ + k) (by omega) (by omega)
      rw [hc] at hk; cases hk
      simpa [inRanges, isLetter] using h
    · cases hk
  have end_ : slice S a₇ S.size = 93 :: slice S (a₇ + 1) S.size := by
    rw [slice_append S (Nat.le_add_right a₇ 1) (by omega)]
    have : slice S a₇ (a₇ + 1) = [93] := by
      apply List.ext_getElem?; intro k
      rw [slice_get]
      cases k with
      | zero => simpa using h93
      | succ k => rw [ite_eq_right (by omega)]; rfl
    rw [this]; rfl
  have last : slice S a₇ j = [93] := by
    apply List.ext_getElem?; intro k
    rw [slice_get]
    cases k with
    | zero => rw [ite_eq_left (by omega)]; simpa using h93
    | succ k => rw [ite_eq_right (by omega)]; rfl
  have rest : slice S a₄ S.size = slice S a₄ a₅ ++ (slice S a₅ a₆ ++ (slice S a₆ a₇ ++ 93 :: slice S (a₇ + 1) S.size)) := by
    rw [slice_append S t5 (by omega), slice_append S t6 (by omega), slice_append S t7 (by omega), end_]
  rcases Pkg00Front16.inv_opt' m4 with ⟨p, m4, hp⟩ | ⟨-, hp⟩
  · obtain ⟨p1, p2, p3⟩ := p
    cases hp
    obtain ⟨b₁, _, _, _, n1, n0, rfl⟩ := inv_seq_some m4
    obtain ⟨_, _, d1, -, rfl, -, -⟩ := visible_ref n1
    obtain ⟨b₂, _, _, _, n2, n3, rfl⟩ := inv_seq_some n0
    obtain ⟨_, _, d2, -, rfl, -, -⟩ := visible_ref n2
    obtain ⟨_, _, d3, -, rfl, -, -⟩ := visible_ref n3
    refine ⟨?_, .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have e1 : lastStop i ([] ++ ([PNode.node 0 a₀ a₁ c1] ++ ([.node 178 a₁ a₂ c2] ++ ([.node 0 a₂ a₃ c3] ++
      (([.node 170 a₃ b₁ d1] ++ ([.node 0 b₁ b₂ d2] ++ [.node 171 b₂ a₄ d3])) ++ ([.node 0 a₄ a₅ c5] ++ ([] ++
        ([.node 0 a₆ a₇ c7] ++ [])))))))) = a₄ := rfl
    rw [e1, rest]
    have := letters_of (a := []) (r := slice S (a₇ + 1) S.size) (by simp) w5 lt w7
    rw [List.nil_append] at this
    rw [this]
    simp (decide := true) only [tailOf, items, itemT, PNode.start, PNode.stop, List.foldl_append, foldl_chars, slice_self,
      last, List.foldl_cons, List.foldl_nil, tailStep, List.nil_append, List.append_nil, List.cons_append, List.map_nil,
      ite_true, ite_false, true_or, or_true, or_false, false_or]
  · cases hp
    refine ⟨?_, .inl ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
    have e1 : lastStop i ([] ++ ([PNode.node 0 a₀ a₁ c1] ++ ([.node 178 a₁ a₂ c2] ++ ([.node 0 a₂ a₃ c3] ++
      ([] ++ ([.node 0 a₃ a₅ c5] ++ ([] ++ ([.node 0 a₆ a₇ c7] ++ [])))))))) = a₂ := rfl
    rw [e1, slice_append S t3 (by omega), rest]
    rw [letters_of (r := slice S (a₇ + 1) S.size) w3 w5 lt w7]
    simp (decide := true) only [tailOf, items, itemT, PNode.start, PNode.stop, List.foldl_append, foldl_chars, slice_self,
      last, List.foldl_cons, List.foldl_nil, tailStep, List.nil_append, List.append_nil, List.cons_append, List.map_nil,
      ite_true, ite_false, true_or, or_true, or_false, false_or]
end shapes

end

/-! ## Selectors -/

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

theorem need_h {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest} (h₁ : OkC (.node n i₁ j₁ cs₁)) (h₂ : OkC (.node n i₂ j₂ cs₂))
    (ls : List Label) (hr : ls ∈ cssReqs n) (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) :
    H C₁.S X₁ C₂.S X₂ (needC h₁ ls hr).1 (needC h₂ ls hr).1 := pickR (fun _ _ h => h.label_eq) ls _ _ h

theorem picks_h (ls : List Label) {cs₁ cs₂ : Forest} (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) :
    All₂ (fun a b => H C₁.S X₁ C₂.S X₂ a.1 b.1) (picks ls cs₁) (picks ls cs₂) :=
  picksR (fun _ _ h => h.label_eq) ls h

theorem pickq_h (ls : List Label) {cs₁ cs₂ : Forest} (h : All₂ (H C₁.S X₁ C₂.S X₂) cs₁ cs₂) :
    (pick? ls cs₁ = none ∧ pick? ls cs₂ = none) ∨
      ∃ r₁ r₂, pick? ls cs₁ = some r₁ ∧ pick? ls cs₂ = some r₂ ∧ H C₁.S X₁ C₂.S X₂ r₁.1 r₂.1 :=
  pickqR (fun _ _ h => h.label_eq) ls h

theorem ident_h (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : [Label.nt NT.CssIdentifier].contains t₁.label = true) : identOfC C₁ t₁ = identOfC C₂ t₂ :=
  identOfC_eq (h.text_of E hl)

/-- The text of an attribute value in a selector (sec-style-sheet-syntax-selectors). -/
theorem attrText_h (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : [Label.nt NT.CssAttributeSelectorValue].contains t₁.label = true) :
    (if C₁.at? t₁.start == some 34 || C₁.at? t₁.start == some 39 then C₁.str (t₁.start + 1) (t₁.stop - 1)
      else C₁.str t₁.start t₁.stop) =
    if C₂.at? t₂.start == some 34 || C₂.at? t₂.start == some 39 then C₂.str (t₂.start + 1) (t₂.stop - 1)
      else C₂.str t₂.start t₂.stop := by
  have hT := h.text_of E hl
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, -⟩ := h.node E hl (by simp)
  have hn : n = NT.CssAttributeSelectorValue := by simpa using hn
  subst hn
  have q₁ := quote_start E.ext₁ hN.d₁
  have q₂ := quote_start E.ext₂ hN.d₂
  have hs := len_eq hT.text hT.in₁ hT.in₂
  have hsub : C₁.str (i₁ + 1) (j₁ - 1) = C₂.str (i₂ + 1) (j₂ - 1) :=
    congrArg cpsToString (slice_sub hT.text hT.in₁ hT.in₂ 1 1)
  have hall : C₁.str i₁ j₁ = C₂.str i₂ j₂ := congrArg cpsToString hT.text
  change j₁ - i₁ = j₂ - i₂ at hs
  change (if C₁.at? i₁ == some 34 || C₁.at? i₁ == some 39 then C₁.str (i₁ + 1) (j₁ - 1) else C₁.str i₁ j₁) =
    if C₂.at? i₂ == some 34 || C₂.at? i₂ == some 39 then C₂.str (i₂ + 1) (j₂ - 1) else C₂.str i₂ j₂
  rcases Nat.lt_or_ge i₁ j₁ with hlt | hge
  · have hh : C₁.at? i₁ = C₂.at? i₂ := T.head hT hlt
    rw [hh, hsub, hall]
  · have q₁ := q₁.resolve_left (by omega)
    have q₂ := q₂.resolve_left (by omega)
    have e₁ : (C₁.at? i₁ == some 34 || C₁.at? i₁ == some 39) = false := by simp [Ctx.at?, q₁]
    have e₂ : (C₂.at? i₂ == some 34 || C₂.at? i₂ == some 39) = false := by simp [Ctx.at?, q₂]
    rw [e₁, e₂]
    simpa using hall

theorem lettersFrom_eq (C : Ctx) (a : Nat) :
    lettersFromC C a = (slice C.S a C.S.size).takeWhile isLetter := rfl

/-- The end of what is before the flags of an attribute selector (sec-style-sheet-syntax-selectors). -/
theorem flags_w (C : Ctx) {X : Ext} (hX : ExtSound External.mayBeEmpty C.S X) {i j : Nat} {cs : Forest}
    (h : DerT C.S X (.node NT.CssAttributeSelector i j cs)) (h₁ : OkC (.node NT.CssAttributeSelector i j (hideL cs))) :
    lettersFromC C (C.skipWs (((pick? [.nt NT.CssAttributeSelectorValue] (hideL cs)).map (·.1.stop)).getD
      (needC h₁ [.nt NT.CssIdentifier] (by decide)).1.stop)) = (tailOf (items C.S i j cs)).takeWhile isLetter := by
  obtain ⟨h2, h3⟩ := flags_eq hX h
  have hz := h.1.2.1
  have key : ((pick? [.nt NT.CssAttributeSelectorValue] (hideL cs)).map (·.1.stop)).getD
      (needC h₁ [.nt NT.CssIdentifier] (by decide)).1.stop = lastStop i cs ∧ lastStop i cs ≤ C.S.size := by
    have hf := hideL_filter h.2
    generalize needC h₁ [.nt NT.CssIdentifier] _ = nm
    obtain ⟨nm, hm, hl⟩ := nm
    generalize hideL cs = fs at hf hm
    subst hf
    have mem := h.2.mem
    rcases h3 with ⟨r₁, a, b, d, r₂, r₃, r₄, rfl, k₁, k₂, k₃, k₄⟩ |
      ⟨r₁, a, b, d, r₂, a', b', d', r₃, a₁, b₁, d₁, r₄, r₅, rfl, k₁, k₂, k₃, k₄, k₅⟩
    · have := (der_le hX (mem (.node NT.CssIdentifier a b d) (by simp))).2
      have ef : ([r₁, .node NT.CssIdentifier a b d, r₂, r₃, r₄].filter (!isRun ·)).map hid =
          [.node NT.CssIdentifier a b (hideL d)] := by
        have e : isRun (.node NT.CssIdentifier a b d) = false := rfl
        simp [k₁, k₂, k₃, k₄, e, hid]
      have eg : lastStop i [r₁, .node NT.CssIdentifier a b d, r₂, r₃, r₄] = b := by
        have e : isRun (.node NT.CssIdentifier a b d) = false := rfl
        simp [lastStop, k₁, k₂, k₃, k₄, e, PNode.stop]
      rw [eg]
      refine ⟨?_, this⟩
      generalize ([r₁, .node NT.CssIdentifier a b d, r₂, r₃, r₄].filter (!isRun ·)).map hid = l at ef hm
      subst ef
      rw [List.mem_singleton] at hm
      subst hm
      rfl
    · have := (der_le hX (mem (.node NT.CssAttributeSelectorValue a₁ b₁ d₁) (by simp))).2
      have e : isRun (.node NT.CssIdentifier a b d) = false := rfl
      have e' : isRun (.node NT.CssAttributeSelectorMatcher a' b' d') = false := rfl
      have e'' : isRun (.node NT.CssAttributeSelectorValue a₁ b₁ d₁) = false := rfl
      have ef : ([r₁, .node NT.CssIdentifier a b d, r₂, .node NT.CssAttributeSelectorMatcher a' b' d', r₃,
          .node NT.CssAttributeSelectorValue a₁ b₁ d₁, r₄, r₅].filter (!isRun ·)).map hid =
          [.node NT.CssIdentifier a b (hideL d), .node NT.CssAttributeSelectorMatcher a' b' (hideL d'),
            .node NT.CssAttributeSelectorValue a₁ b₁ (hideL d₁)] := by
        simp [k₁, k₂, k₃, k₄, k₅, e, e', e'', hid]
      have eg : lastStop i [r₁, .node NT.CssIdentifier a b d, r₂, .node NT.CssAttributeSelectorMatcher a' b' d', r₃,
          .node NT.CssAttributeSelectorValue a₁ b₁ d₁, r₄, r₅] = b₁ := by
        simp [lastStop, k₁, k₂, k₃, k₄, k₅, e, e', e'', PNode.stop]
      rw [eg]
      refine ⟨?_, this⟩
      generalize ([r₁, .node NT.CssIdentifier a b d, r₂, .node NT.CssAttributeSelectorMatcher a' b' d', r₃,
          .node NT.CssAttributeSelectorValue a₁ b₁ d₁, r₄, r₅].filter (!isRun ·)).map hid = l at ef hm
      subst ef
      rfl
  rw [lettersFrom_eq, key.1, skipWs_slice C key.2 (Nat.le_refl _)]
  exact h2

/-- **An attribute selector** (sec-style-sheet-syntax-selectors): name, matcher, value and flags. -/
theorem attribute_w (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (hN : N C₁.S X₁ C₂.S X₂ NT.CssAttributeSelector i₁ j₁ c₁ i₂ j₂ c₂)
    (h₁ : OkC (.node NT.CssAttributeSelector i₁ j₁ (hideL c₁))) (h₂ : OkC (.node NT.CssAttributeSelector i₂ j₂ (hideL c₂))) :
    wSimple (Full.attributeOf C₁ _ h₁) = wSimple (Full.attributeOf C₂ _ h₂) := by
  have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
  have f₁ := flags_w C₁ E.ext₁ hN.d₁ h₁
  have f₂ := flags_w C₂ E.ext₂ hN.d₂ h₂
  rw [← hN.its] at f₂
  have hf := f₁.trans f₂.symm
  have hnm := ident_h E (need_h h₁ h₂ [.nt NT.CssIdentifier] (by decide) hk)
    (needC h₁ [.nt NT.CssIdentifier] (by decide)).2.2
  unfold Full.attributeOf
  simp only [dite_true, wSimple]
  rw [hnm, hf]
  congr 1
  · rcases pickq_h [.nt NT.CssAttributeSelectorMatcher] hk with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
    · rw [g1, g2]; rfl
    · rw [g1, g2, Option.map_some, Option.map_some, (g3.text_of E r₁.2.2).textOf]
  · rcases pickq_h [.nt NT.CssAttributeSelectorValue] hk with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
    · rw [g1, g2]; rfl
    · rw [g1, g2]
      exact congrArg some (attrText_h E g3 r₁.2.2)

/-- **A type or universal selector** (sec-style-sheet-syntax-selectors): name and namespace. -/
theorem type_w (E : Inputs C₁ X₁ C₂ X₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (hN : N C₁.S X₁ C₂.S X₂ n i₁ j₁ c₁ i₂ j₂ c₂) (h₁ : OkC (.node n i₁ j₁ (hideL c₁))) (h₂ : OkC (.node n i₂ j₂ (hideL c₂))) :
    wSimple (typeOf C₁ _ h₁) = wSimple (typeOf C₂ _ h₂) := by
  have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
  unfold typeOf
  have hf : (if hn : n = NT.CssTypeSelector then identOfC C₁ (needC h₁ [.nt NT.CssIdentifier] (by subst hn; decide)).1 else "*") =
      if hn : n = NT.CssTypeSelector then identOfC C₂ (needC h₂ [.nt NT.CssIdentifier] (by subst hn; decide)).1 else "*" := by
    split
    · rename_i hn
      subst hn
      exact ident_h E (need_h h₁ h₂ [.nt NT.CssIdentifier] (by decide) hk) (needC h₁ [.nt NT.CssIdentifier] (by decide)).2.2
    · rfl
  dsimp only
  rw [hf]
  rcases pickq_h [.nt NT.CssTypeSelectorNamespace] hk with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
  · rw [g1, g2]; rfl
  · rw [g1, g2]
    have hT := g3.text_of E r₁.2.2
    have hc := g3.children E
    obtain ⟨m, a₁, b₁, d₁, a₂, b₂, d₂, e₁, e₂, hM, hm, -⟩ := g3.node E r₁.2.2 (by simp)
    have hm : m = NT.CssTypeSelectorNamespace := by simpa using hm
    subst hm
    have s₁ := ns_start E.ext₁ hM.d₁
    have s₂ := ns_start E.ext₂ hM.d₂
    have hl := len_eq hT.text hT.in₁ hT.in₂
    have hs : (C₁.at? r₁.1.start == some 124) = (C₂.at? r₂.1.start == some 124) := by
      rw [e₁, e₂] at hl ⊢
      simp only [PNode.start, PNode.stop] at hl ⊢
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      unfold Ctx.at?
      rw [s₁, s₂]; omega
    dsimp only
    rw [hs]
    split
    · rcases pickq_h [.nt NT.CssIdentifier] hc with ⟨k1, k2⟩ | ⟨q₁, q₂, k1, k2, k3⟩
      · rw [k1, k2]; rfl
      · rw [k1, k2]
        simp only [wSimple, ident_h E k3 q₁.2.2]
    · rfl

/-- The combinator of a node (sec-style-sheet-abstract-syntax). -/
theorem combinator_w (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) :
    combinatorOf C₁ t₁ = combinatorOf C₂ t₂ := by
  have hk := h.children E
  have hf : All₂ (fun a b => H C₁.S X₁ C₂.S X₂ a b ∧ a.label = .nt NT.CssCombinatorSymbol)
      (t₁.children.filter fun c => c.label == .nt NT.CssCombinatorSymbol)
      (t₂.children.filter fun c => c.label == .nt NT.CssCombinatorSymbol) := by
    generalize t₁.children = l at hk ⊢
    generalize t₂.children = l' at hk ⊢
    induction hk with
    | nil => exact .nil
    | @cons a b as bs hab _ ih =>
      simp only [List.filter_cons, ← hab.label_eq]
      by_cases hc : (a.label == .nt NT.CssCombinatorSymbol) = true
      · simp only [hc, ite_true]; exact .cons ⟨hab, by simpa using hc⟩ ih
      · simp only [hc, ite_false, Bool.false_eq_true]; exact ih
  unfold combinatorOf
  rcases lastR hf with ⟨h1, h2⟩ | ⟨a, b, h1, h2, ⟨h3, h4⟩, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only
    rw [(h3.text_of E (ls := [.nt NT.CssCombinatorSymbol]) (by rw [h4]; decide)).textOf]

/-- An item of a complex selector without positions (sec-style-sheet-syntax-selectors). -/
def wItem : ComplexItem → ComplexItem
  | .comb c => .comb c
  | .compound ss _ => .compound (wSimples ss) zeroSpan

theorem assemble_w : ∀ (q : Option CssCombinator) (l : List ComplexItem),
    wRelatives (assemble q l) = assemble q (l.map wItem)
  | _, [] => rfl
  | q, .comb c :: l => by simp only [assemble, List.map_cons, wItem, assemble_w _ l]
  | q, .compound ss s :: l => by simp only [assemble, List.map_cons, wItem, wRelatives, wRelative, assemble_w _ l]

/-- `selectorListOf` for the trees smaller than `k`: the hypothesis of the induction on the size of the
    parse tree (sec-style-sheet-syntax-selectors). -/
def WBelow (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (k : Nat) : Prop :=
  ∀ t₁ t₂, sizeOf t₁ < k → H C₁.S X₁ C₂.S X₂ t₁ t₂ → ∀ (h₁ : OkC t₁) (h₂ : OkC t₂),
    wList (selectorListOf C₁ t₁ h₁) = wList (selectorListOf C₂ t₂ h₂)

/-- **A simple selector with its names** (sec-style-sheet-syntax-selectors). -/
theorem simpleAlt_w (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : WBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (hl : simpleAlts.contains t₁.label = true) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    wSimple (simpleAltOf C₁ t₁ h₁) = wSimple (simpleAltOf C₂ t₂ h₂) := by
  have ht := h
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ := h.node E hl (by simp [simpleAlts])
  rw [simpleAltOf, simpleAltOf]
  simp only [simpleAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hn
  have hargs : ∀ a : Option CssSelectorList, wArgs a = a.map wList := fun a => by cases a <;> rfl
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp (decide := true) only [ite_true, ite_false, dite_true, dite_false, wSimple]; done)
    | (simp (decide := true) only [ite_true, ite_false]; exact type_w E hN h₁ h₂)
    | (simp (decide := true) only [ite_true, ite_false]; exact attribute_w E hN h₁ h₂)
    | (simp (decide := true) only [ite_true, ite_false, wSimple]
       have hh := ht.text_of E (ls := [.nt NT.CssPercentage]) (by simp [PNode.label])
       have hh := hh.textOf
       exact congrArg (CssSimpleSelector.percentage · zeroSpan) hh)
    | skip
  all_goals
    replace hk : All₂ (H C₁.S X₁ C₂.S X₂) (hideL c₁) (hideL c₂) := hk
    have hnm := ident_h E (need_h h₁ h₂ [.nt NT.CssIdentifier] (by decide) hk)
      (needC h₁ [.nt NT.CssIdentifier] (by decide)).2.2
    simp (decide := true) only [ite_true, ite_false, dite_true, wSimple, hnm, hargs]
    try
      rcases pickq_h [.nt NT.CssPseudoArguments] hk with ⟨g1, g2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, g1, g2, g3⟩
      · simp only [g1, g2]
      · simp only [g1, g2, Option.map_some,
          IH _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) g3 (child_okC h₁ u₁) (child_okC h₂ u₂)]

/-- A `CssSimpleSelector` node (sec-style-sheet-syntax-selectors). -/
theorem simple_w (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : WBelow C₁ X₁ C₂ X₂ k) {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k)
    (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (hl : t₁.label = .nt NT.CssSimpleSelector) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    wSimple (simpleOf C₁ t₁ h₁) = wSimple (simpleOf C₂ t₂ h₂) := by
  obtain ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN, hn, hk⟩ :=
    h.node E (ls := [.nt NT.CssSimpleSelector]) (by rw [hl]; decide) (by simp)
  have hn : n = NT.CssSimpleSelector := by simpa using hn
  subst hn
  rw [simpleOf, simpleOf]
  simp only [dite_true]
  have hf := need_h h₁ h₂ simpleAlts (by decide) hk
  generalize needC h₁ simpleAlts _ = f₁ at hf ⊢
  generalize needC h₂ simpleAlts _ = f₂ at hf ⊢
  obtain ⟨f₁, u₁, l₁⟩ := f₁
  obtain ⟨f₂, u₂, l₂⟩ := f₂
  exact simpleAlt_w E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child u₁) hz)) hf l₁ _ _

/-- **A compound selector with its names** (sec-style-sheet-syntax-selectors). -/
theorem compound_w (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : WBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    wSimples (compoundOf C₁ t₁ h₁) = wSimples (compoundOf C₂ t₂ h₂) := by
  have hk := h.children E
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ | ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · rw [compoundOf, compoundOf, wSimples_map, wSimples_map, List.map_map, List.map_map]
    refine (picks_h [.nt NT.CssSimpleSelector, .nt NT.CssNth] hk).attach_map ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    simp only [Function.comp]
    dsimp only at hab
    have hlab := hab.label_eq
    by_cases hc : (a.label == .nt NT.CssNth) = true
    · rw [ite_eq_left hc, ite_eq_left (hlab ▸ hc)]
      simp only [wSimple, H.noWs E hab]
    · rw [ite_eq_right hc, ite_eq_right (hlab ▸ hc)]
      refine simple_w E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child ha) hz)) hab ?_ _ _
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hl
      exact hl.resolve_right (by simpa using hc)
  · rw [compoundOf, compoundOf]

/-- **A complex selector with its names** (sec-style-sheet-syntax-selectors). -/
theorem complex_w (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : WBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    wComplex (complexOf C₁ t₁ h₁) = wComplex (complexOf C₂ t₂ h₂) := by
  have hk := h.children E
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ | ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · rw [complexOf, complexOf]
    simp only [wComplex, assemble_w, List.map_map]
    congr 2
    refine (picks_h [.nt NT.CssCombinatorSymbol, .nt NT.CssCombinator, .nt NT.CssPseudoCombinator,
        .nt NT.CssCompoundSelector, .nt NT.CssPseudoCompoundSelector] hk).attach_map ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    simp only [Function.comp]
    dsimp only at hab
    have hlab := hab.label_eq
    by_cases hc : (a.label == .nt NT.CssCombinatorSymbol) = true
    · have hc' : (b.label == .nt NT.CssCombinatorSymbol) = true := hlab ▸ hc
      simp only [hc, hc', ite_true]
      rw [(hab.text_of E (ls := [.nt NT.CssCombinatorSymbol])
        (by rw [show a.label = _ by simpa using hc]; decide)).textOf]
    have hc' : ¬ (b.label == .nt NT.CssCombinatorSymbol) = true := hlab ▸ hc
    simp only [hc, hc', ite_false, Bool.false_eq_true]
    by_cases hd : (a.label == .nt NT.CssCombinator || a.label == .nt NT.CssPseudoCombinator) = true
    · have hd' : (b.label == .nt NT.CssCombinator || b.label == .nt NT.CssPseudoCombinator) = true := hlab ▸ hd
      simp only [hd, hd', ite_true, combinator_w E hab]
    have hd' : ¬ (b.label == .nt NT.CssCombinator || b.label == .nt NT.CssPseudoCombinator) = true := hlab ▸ hd
    simp only [hd, hd', ite_false, Bool.false_eq_true, wItem,
      compound_w E IH (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child ha) hz)) hab (child_okC h₁ ha) (child_okC h₂ hb)]
  · rw [complexOf, complexOf]; rfl

/-- **A selector list with its names** (sec-style-sheet-syntax-selectors), for every size. -/
theorem list_w (E : Inputs C₁ X₁ C₂ X₂) : ∀ k, WBelow C₁ X₁ C₂ X₂ k := by
  intro k
  induction k with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro t₁ t₂ hz h h₁ h₂
    have hk := h.children E
    rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ | ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
    · rw [selectorListOf, selectorListOf]
      simp only [wList, wComplexes_map, List.map_map]
      congr 1
      refine (picks_h [.nt NT.CssComplexSelector, .nt NT.CssPseudoComplexSelector] hk).attach_map ?_
      rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
      exact complex_w E ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child ha) (Nat.le_of_lt_succ hz))) hab _ _
    · rw [selectorListOf, selectorListOf]; rfl

/-! ## Rules -/

theorem map_all {α β γ : Type} {R : α → β → Prop} {l : List α} {l' : List β} {f : α → γ} {g : β → γ}
    (h : All₂ R l l') (hf : ∀ a b, R a b → f a = g b) : l.map f = l'.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, hf _ _ h, ih]

/-- The text of a value without its comments (sec-style-sheet-syntax-values). -/
theorem value_w (E : Inputs C₁ X₁ C₂ X₂) {l₁ l₂ : List PNode}
    (h : All₂ (fun a b => H C₁.S X₁ C₂.S X₂ a b ∧ a.label = .nt NT.CssValueItem) l₁ l₂) :
    Full.valueOf C₁ l₁ = Full.valueOf C₂ l₂ := by
  unfold Full.valueOf
  dsimp only
  congr 2
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    have hc : (a.children.any fun c => c.label == .nt NT.CssComment) = b.children.any fun c => c.label == .nt NT.CssComment := by
      have hk := hab.1.children E
      generalize a.children = x at hk ⊢
      generalize b.children = y at hk ⊢
      induction hk with
      | nil => rfl
      | cons h _ ih => simp only [List.any_cons, h.label_eq, ih]
    have hT := T.cps (hab.1.text_of E (ls := [.nt NT.CssValueItem]) (by rw [hab.2]; decide))
    simp only [List.filter_cons, hc]
    split
    · simp only [List.flatMap_cons, ih, hT]
    · exact ih

theorem items_w {l₁ l₂ : Forest} (h : All₂ (H C₁.S X₁ C₂.S X₂) l₁ l₂) :
    All₂ (fun a b => H C₁.S X₁ C₂.S X₂ a b ∧ a.label = .nt NT.CssValueItem)
      (l₁.filter fun c => c.label == .nt NT.CssValueItem) (l₂.filter fun c => c.label == .nt NT.CssValueItem) := by
  induction h with
  | nil => exact .nil
  | @cons a b as bs hab _ ih =>
    simp only [List.filter_cons, ← hab.label_eq]
    by_cases hc : (a.label == .nt NT.CssValueItem) = true
    · simp only [hc, ite_true]; exact .cons ⟨hab, by simpa using hc⟩ ih
    · simp only [hc, ite_false, Bool.false_eq_true]; exact ih

theorem all₂_append {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β} (h : All₂ R a b) (h' : All₂ R c d) :
    All₂ R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

/-- The first tree of a node begins in it (sec-grammar-notation-abstract-syntax). -/
theorem first_start {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {n i j : Nat} {t : PNode}
    {ts : Forest} (h : DerT S X (.node n i j (t :: ts))) : i ≤ t.start := by
  obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, -⟩ := h
  exact (tiled_of_match visible_hidden hX hm rfl).1

theorem hide_property (a b : Nat) (d r : Forest) : hideL (.node NT.CssDeclarationProperty a b d :: r) =
    .node NT.CssDeclarationProperty a b (hideL d) :: hideL r := by
  have h : grammar.hidden NT.CssDeclarationProperty = false := by decide +kernel
  simp only [hideL, hideT, h, Bool.false_eq_true, ite_false, List.singleton_append]

theorem need_property {i j a b : Nat} {d r : Forest}
    (h : OkC (.node NT.CssDeclaration i j (hideL (.node NT.CssDeclarationProperty a b d :: r)))) :
    (needC h [.nt NT.CssDeclarationProperty] (by decide)).1 = .node NT.CssDeclarationProperty a b (hideL d) := by
  unfold needC
  generalize reqC_has h (ls := [.nt NT.CssDeclarationProperty]) (by decide) = q
  revert q
  rw [hide_property]
  intro q
  rfl

/-- **A declaration with its property and value** (sec-style-sheet-syntax-rules). -/
theorem declaration_w (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (hN : N C₁.S X₁ C₂.S X₂ NT.CssDeclaration i₁ j₁ c₁ i₂ j₂ c₂) (h₁ : OkC (.node NT.CssDeclaration i₁ j₁ (hideL c₁)))
    (h₂ : OkC (.node NT.CssDeclaration i₂ j₂ (hideL c₂))) :
    wNode (.declaration (declarationOf C₁ _ h₁)) = wNode (.declaration (declarationOf C₂ _ h₂)) := by
  have hk := kids_rel hN.d₁.2 hN.d₂.2 hN.its
  have hv := need_h h₁ h₂ [.nt NT.CssValue] (by decide) hk
  have hp : C₁.str i₁ (needC h₁ [.nt NT.CssDeclarationProperty] (by decide)).1.stop =
      C₂.str i₂ (needC h₂ [.nt NT.CssDeclarationProperty] (by decide)).1.stop := by
    obtain ⟨a₁, b₁, d₁, r₁, rfl⟩ := decl_first hN.d₁
    obtain ⟨a₂, b₂, d₂, r₂, rfl⟩ := decl_first hN.d₂
    rw [need_property, need_property]
    have hh := need_h h₁ h₂ [.nt NT.CssDeclarationProperty] (by decide) hk
    rw [need_property, need_property] at hh
    obtain ⟨h3, -, -⟩ := items_cons_inj hN.its
    have w₁ := first_start E.ext₁ hN.d₁
    have w₂ := first_start E.ext₂ hN.d₂
    have ht := (hh.text_of E (ls := [.nt NT.CssDeclarationProperty]) (by simp [PNode.label])).text
    have z₁ := (der_le E.ext₁ (hN.d₁.2.mem _ (.head _))).1
    have z₂ := (der_le E.ext₂ (hN.d₂.2.mem _ (.head _))).1
    simp only [PNode.start, PNode.stop] at h3 ht z₁ z₂ w₁ w₂
    show cpsToString (slice C₁.S i₁ b₁) = cpsToString (slice C₂.S i₂ b₂)
    refine congrArg cpsToString ?_
    rw [slice_append C₁.S w₁ z₁, slice_append C₂.S w₂ z₂, h3, ht]
  unfold declarationOf
  simp only [dite_true, wNode, hp, value_w E (all₂_append (items_w hk) (items_w (hv.children E))), valueItems]

/-- `blockOf` for the trees smaller than `k` (sec-style-sheet-syntax-rules). -/
def BBelow (C₁ : Ctx) (X₁ : Ext) (C₂ : Ctx) (X₂ : Ext) (k : Nat) : Prop :=
  ∀ t₁ t₂, sizeOf t₁ < k → H C₁.S X₁ C₂.S X₂ t₁ t₂ → ∀ (h₁ : OkC t₁) (h₂ : OkC t₂),
    wNodes (blockOf C₁ t₁ h₁) = wNodes (blockOf C₂ t₂ h₂)

/-- A rule, an at-rule or a declaration with its names (sec-style-sheet-syntax-rules). -/
theorem item_w (E : Inputs C₁ X₁ C₂ X₂) {k : Nat} (IH : BBelow C₁ X₁ C₂ X₂ k)
    {t₁ t₂ : PNode} (hz : sizeOf t₁ ≤ k) (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    wNode (Full.itemOf C₁ t₁ h₁) = wNode (Full.itemOf C₂ t₂ h₂) := by
  have hk := h.children E
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ | ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · replace hk : All₂ (H C₁.S X₁ C₂.S X₂) (hideL c₁) (hideL c₂) := hk
    rw [Full.itemOf, Full.itemOf]
    by_cases e1 : n = NT.CssRule
    · subst e1
      simp only [dite_true]
      have hs := list_w E _ _ _ (Nat.lt_succ_self _) (need_h h₁ h₂ [.nt NT.CssSelectorList] (by decide) hk)
        (child_okC h₁ (needC h₁ [.nt NT.CssSelectorList] (by decide)).2.1)
        (child_okC h₂ (needC h₂ [.nt NT.CssSelectorList] (by decide)).2.1)
      have hf := need_h h₁ h₂ [.nt NT.CssBlock] (by decide) hk
      generalize needC h₁ [.nt NT.CssBlock] _ = f₁ at hf ⊢
      generalize needC h₂ [.nt NT.CssBlock] _ = f₂ at hf ⊢
      obtain ⟨f₁, u₁, l₁⟩ := f₁
      obtain ⟨f₂, u₂, l₂⟩ := f₂
      dsimp only at hf ⊢
      simp only [wNode, hs, IH _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) hf (child_okC h₁ u₁) (child_okC h₂ u₂)]
    by_cases e2 : n = NT.CssAtRule
    · subst e2
      have e1' : ¬ NT.CssAtRule = NT.CssRule := by decide
      simp only [e1', dite_false, dite_true]
      have hnm := ident_h E (need_h h₁ h₂ [.nt NT.CssIdentifier] (by decide) hk)
        (needC h₁ [.nt NT.CssIdentifier] (by decide)).2.2
      have hv := value_w E (items_w ((need_h h₁ h₂ [.nt NT.CssValue] (by decide) hk).children E))
      rcases pickq_h [.nt NT.CssBlock] hk with ⟨h1, h2⟩ | ⟨⟨r₁, u₁, l₁⟩, ⟨r₂, u₂, l₂⟩, h1, h2, h3⟩
      · simp only [h1, h2, wNode, wBlock, hnm, valueItems, hv]
      · simp only [h1, h2, wNode, wBlock, hnm, valueItems, hv]
        rw [IH _ _ (Nat.lt_of_lt_of_le (size_child u₁) hz) h3 _ _]
    · simp only [e1, e2, dite_false]
      by_cases e3 : n = NT.CssDeclaration
      · subst e3; exact declaration_w E hN h₁ h₂
      · unfold declarationOf
        simp only [e3, dite_false, wNode]
  · rw [Full.itemOf, Full.itemOf]; rfl

/-- **The items of a block with their names and values** (sec-style-sheet-syntax-rules), for every size. -/
theorem block_w (E : Inputs C₁ X₁ C₂ X₂) : ∀ k, BBelow C₁ X₁ C₂ X₂ k := by
  intro k
  induction k with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro t₁ t₂ hz h h₁ h₂
    have hk := h.children E
    rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ | ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
    · rw [blockOf, blockOf, wNodes_map, wNodes_map, List.map_map, List.map_map]
      refine (picks_h [.nt NT.CssBlockItem] hk).attach_map ?_
      rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
      simp only [Function.comp]
      dsimp only at hab
      have za : sizeOf a ≤ k := Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child ha) (Nat.le_of_lt_succ hz))
      have oa : OkC a := child_okC h₁ ha
      have ob : OkC b := child_okC h₂ hb
      show wNode (blockItemOf C₁ a oa) = wNode (blockItemOf C₂ b ob)
      obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', hk'⟩ := hab.node E hl (by simp)
      have hn' : n' = NT.CssBlockItem := by simpa using hn'
      subst hn'
      rw [blockItemOf, blockItemOf]
      simp only [dite_true]
      have hf := need_h oa ob blockItemAlts (by decide) hk'
      generalize needC oa blockItemAlts _ = f₁ at hf ⊢
      generalize needC ob blockItemAlts _ = f₂ at hf ⊢
      obtain ⟨f₁, u₁, l₁⟩ := f₁
      obtain ⟨f₂, u₂, l₂⟩ := f₂
      exact item_w E ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_child u₁) za)) hf _ _
    · rw [blockOf, blockOf]

/-- **The style sheet with its names and values** (sec-style-sheet-abstract-syntax). -/
theorem sheet_w (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂)
    (h₁ : OkC t₁) (h₂ : OkC t₂) : wSheet (sheetOf C₁ t₁ h₁) = wSheet (sheetOf C₂ t₂ h₂) := by
  have hk := h.children E
  rcases h.cases E.ext₁ E.ext₂ with ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, hN⟩ | ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, -⟩
  · replace hk : All₂ (H C₁.S X₁ C₂.S X₂) (hideL c₁) (hideL c₂) := hk
    simp only [sheetOf, wSheet, wNodes_map]
    congr 1
    rw [List.map_filterMap, List.map_filterMap]
    have go : ∀ {l : List {c // c ∈ hideL c₁ ∧ [Label.nt NT.CssTopLevelItem].contains c.label = true}}
        {l' : List {c // c ∈ hideL c₂ ∧ [Label.nt NT.CssTopLevelItem].contains c.label = true}},
        All₂ (fun a b => H C₁.S X₁ C₂.S X₂ a.1 b.1) l l' →
        ∀ {f : {x // x ∈ l} → Option CssNode} {g : {x // x ∈ l'} → Option CssNode},
          (∀ a b, H C₁.S X₁ C₂.S X₂ a.1.1 b.1.1 → f a = g b) →
          l.attach.filterMap f = l'.attach.filterMap g := by
      intro l l' h f g hf
      have := h.attach_map (f := f) (g := g) hf
      have e : ∀ {α : Type} (l : List α) (f : α → Option CssNode), l.filterMap f = (l.map f).filterMap id := by
        intro α l f; rw [List.filterMap_map]; rfl
      rw [e l.attach f, e l'.attach g, this]
    refine go (picks_h [.nt NT.CssTopLevelItem] hk) ?_
    rintro ⟨⟨a, ha, hl⟩, _⟩ ⟨⟨b, hb, hl'⟩, _⟩ hab
    dsimp only at hab ⊢
    have oa : OkC a := child_okC h₁ ha
    have ob : OkC b := child_okC h₂ hb
    obtain ⟨n', a₁, b₁, d₁, a₂, b₂, d₂, rfl, rfl, hQ, hn', hk'⟩ := hab.node E hl (by simp)
    have hn' : n' = NT.CssTopLevelItem := by simpa using hn'
    subst hn'
    simp only [dite_true, Option.map_some]
    exact congrArg some (item_w E (block_w E _) (Nat.le_refl _) (need_h oa ob _ _ hk') _ _)
  · simp only [sheetOf]; rfl

/-- The style sheets of a component (sec-style-element). -/
theorem sheets_w (E : Inputs C₁ X₁ C₂ X₂) {t₁ t₂ : PNode} (h : H C₁.S X₁ C₂.S X₂ t₁ t₂) (h₁ : OkC t₁) (h₂ : OkC t₂) :
    (sheetsOf C₁ t₁).map wSheet = (sheetsOf C₂ t₂).map wSheet := by
  unfold sheetsOf
  rw [List.map_map, List.map_map]
  have ok : ∀ {t c : PNode}, OkC t → c ∈ t.children → OkC c := by
    intro t c h hc
    cases t with
    | ext => cases hc
    | node => exact child_okC h hc
  have := map_all (picks_h [.nt NT.StyleElement] (h.children E))
    (f := fun s => (wSheet (match pick? [.nt NT.Css] s.1.children with
      | some css => if h : complete cssReqs css.1 = true then sheetOf C₁ css.1 h
        else { children := [], span := spanOf css.1 }
      | none => { children := [], span := spanOf s.1 })))
    (g := fun s => (wSheet (match pick? [.nt NT.Css] s.1.children with
      | some css => if h : complete cssReqs css.1 = true then sheetOf C₂ css.1 h
        else { children := [], span := spanOf css.1 }
      | none => { children := [], span := spanOf s.1 }))) (by
    intro a b hab
    rcases pickq_h [.nt NT.Css] (hab.children E) with ⟨g1, g2⟩ | ⟨r₁, r₂, g1, g2, g3⟩
    · rw [g1, g2]; rfl
    · rw [g1, g2]
      have o₁ : OkC r₁.1 := ok (ok h₁ a.2.1) r₁.2.1
      have o₂ : OkC r₂.1 := ok (ok h₂ b.2.1) r₂.2.1
      dsimp only
      rw [dite_eq_left o₁, dite_eq_left o₂]
      exact sheet_w E g3 o₁ o₂)
  exact this

end

/-! ## The style sheets of the component -/

theorem zip_snd {α β γ : Type} (f : β → γ) : ∀ (l : List α) (l' : List β),
    (l.zip l').map (fun p => f p.2) = (l'.map f).take (l.zip l').length
  | [], _ => by simp
  | _ :: _, [] => rfl
  | _ :: l, b :: l' => by simp only [List.zip_cons_cons, List.map_cons, List.length_cons, List.take_succ_cons, zip_snd f l l']

/-- **The style sheets of two source texts that differ only in the white space of `_` and `__`** have the same
    rules, selectors, names and values (notation.tests.whitespace-insignificant, sec-style-element). -/
theorem styles_w {C₁ C₂ : Ctx} {X₁ X₂ : Ext} (E : Inputs C₁ X₁ C₂ X₂) (hs : SameUpToWs C₁.S X₁ C₂.S X₂)
    {c₁ c₂ : Component} (k₁ : constructFull C₁ X₁ = some c₁) (k₂ : constructFull C₂ X₂ = some c₂)
    (hl : c₁.styles.length = c₂.styles.length) :
    c₁.styles.map (wSheet ·.sheet) = c₂.styles.map (wSheet ·.sheet) := by
  obtain ⟨its, ⟨Γ₁, ts₁, h₁, i₁⟩, Γ₂, ts₂, h₂, i₂⟩ := hs
  have hi := i₁.trans i₂.symm
  obtain ⟨b₁, Δ₁, cs₁, hb₁, rfl, -, n₁⟩ := visible_ref h₁
  obtain ⟨b₂, Δ₂, cs₂, hb₂, rfl, -, n₂⟩ := visible_ref h₂
  have hw : ¬ (goal = NT.OptionalWhiteSpace ∨ goal = NT.RequiredWhiteSpace) := by decide
  have D₁ := der_of_match E.ext₁ h₁ (Nat.zero_le _) rfl
  have D₂ := der_of_match E.ext₂ h₂ (Nat.zero_le _) rfl
  have hi' : items C₁.S 0 C₁.S.size cs₁ = items C₂.S 0 C₂.S.size cs₂ := by
    simpa [items, itemT, hw, PNode.start, PNode.stop, slice_self] using hi
  have hk := kids_rel D₁.1.2 D₂.1.2 hi'
  have f₁ := forest_of E.ext₁ h₁
  have f₂ := forest_of E.ext₂ h₂
  have o₁ := parseForest_cssComplete _ _ f₁
  have o₂ := parseForest_cssComplete _ _ f₂
  have hh : ∀ {S : Array Nat} {X : Ext} (n : Nat) (cs : Forest), DerL S X [.node goal 0 n cs] →
      hideL [.node goal 0 n cs] = [.node goal 0 n (hideL cs)] := by
    intro S X n cs D
    have hr : isRun (.node goal 0 n cs) = false := by
      show (goal == NT.OptionalWhiteSpace || goal == NT.RequiredWhiteSpace) = false
      decide
    rw [hideL_filter D]
    simp only [List.filter_cons, hr, Bool.not_false, ite_true, List.filter_nil, List.map_cons, List.map_nil, hid]
  have hHgoal : H C₁.S X₁ C₂.S X₂ (.node goal 0 C₁.S.size (hideL cs₁)) (.node goal 0 C₂.S.size (hideL cs₂)) := by
    refine ⟨.node goal 0 C₁.S.size cs₁, .node goal 0 C₂.S.size cs₂, rfl, rfl, D₁.1, D₂.1, ?_, ?_⟩
    · simp only [itemT, hw, ite_false, hi']
    · simp [itemT, hw]
  rw [hh _ _ D₁] at f₁ o₁
  rw [hh _ _ D₂] at f₂ o₂
  have one : ∀ {t : PNode}, completeL cssReqs [t] = true → OkC t := by
    intro t h; simpa [completeL] using h
  have hs := sheets_w E hHgoal (one o₁) (one o₂)
  unfold constructFull at k₁ k₂
  rw [f₁] at k₁
  rw [f₂] at k₂
  obtain ⟨d₁, -, rfl⟩ := Option.map_eq_some_iff.mp k₁
  obtain ⟨d₂, -, rfl⟩ := Option.map_eq_some_iff.mp k₂
  dsimp only at hl ⊢
  simp only [List.length_map] at hl
  rw [List.map_map, List.map_map]
  simp only [Function.comp_def]
  rw [zip_snd, zip_snd, hl, hs]

end SvelteSyntax.Pkg00Front16
