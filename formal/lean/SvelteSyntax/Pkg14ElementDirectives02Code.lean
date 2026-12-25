/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: the codes of the failures at
  `@attach` (attach.fragment, attach.whitespace; sec-grammar-notation-syntax-errors): the classifiers
  `Int.classifyInt`, `classifyBlk` and `classifyMarkup` on failures of the shapes `FragFail` and
  `SpaceFail`.
-/
import SvelteSyntax.Pkg14ElementDirectives02Stop
import SvelteSyntax.Pkg02Markup01

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (Stk skipWs_eq markerOf_eq)
open SvelteSyntax.Pkg02Markup01 (cpAt_some)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {k p pm q t u n : Nat} {fs rest : Stk} {ex : Expected}
  {ts : Bool}

/-- `@attach` -/
def kAttach : List Nat := [64, 97, 116, 116, 97, 99, 104]

/-! ## The text of the tag -/

theorem backWhile_to {f : Nat → Bool} {a : Nat} : ∀ (n i : Nat), a ≤ i → i - a ≤ n →
    (∀ m, a ≤ m → m < i → f (cpAt S m) = true) → (0 < a → f (cpAt S (a - 1)) = false) →
    backWhile S f n i = a := by
  intro n
  induction n with
  | zero => intro i h1 h2 _ _; simp only [backWhile]; omega
  | succ n ih =>
    intro i h1 h2 h3 h4
    simp only [backWhile]
    by_cases he : i = a
    · subst he
      by_cases h0 : 0 < i
      · simp [h4 h0]
      · simp [h0]
    · have hc : (decide (i > 0) && f (cpAt S (i - 1))) = true := by
        rw [h3 (i - 1) (by omega) (by omega)]; simp; omega
      rw [ite_eq_left hc]
      exact ih (i - 1) (by omega) (by omega) (fun m h5 h6 => h3 m h5 (by omega)) h4

/-- The code points of `@attach` at `u`. -/
theorem attach_cp (hl : litAt S false kAttach u = true) : cpAt S u = 64 ∧ cpAt S (u + 1) = 97 ∧
    cpAt S (u + 2) = 116 ∧ cpAt S (u + 3) = 116 ∧ cpAt S (u + 4) = 97 ∧ cpAt S (u + 5) = 99 ∧
    cpAt S (u + 6) = 104 := by
  have g := fun (m : Nat) (h : m < 7) => cpAt_some (Pkg09ControlFlow01.litAt_get hl m h)
  exact ⟨g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega),
    g 6 (by omega)⟩

theorem attach_size (hl : litAt S false kAttach u = true) : u + 7 ≤ S.size := by
  have := (Array.getElem?_eq_some_iff.mp (Pkg09ControlFlow01.litAt_get hl 6 (by decide))).1
  omega

/-- The tag that is read at a position inside or just after `{@attach` (sec-blocks-syntax-errors,
    `Errors.tagAt`). -/
theorem tagAt_attach (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kAttach u = true)
    (h1 : 1 ≤ n) (h7 : n ≤ 7) : tagAt S (u + n) = some (t, u) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := attach_cp hl
  have hsz := attach_size hl
  have hle := hw.1
  have hlast : isWs (cpAt S (u + n - 1)) = false ∧ cpAt S (u + n - 1) ≠ 123 := by
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one, c0, c1, c2, c3, c4, c5, c6] <;> decide
  have b1 : backWhile S isWs S.size (u + n) = u + n :=
    backWhile_to _ _ (Nat.le_refl _) (by omega) (fun m h1 h2 => by omega) fun _ => hlast.1
  have b2 : backWhile S isAsciiLetter S.size (u + n) = u + 1 := by
    refine backWhile_to _ _ (by omega) (by omega) (fun m h1 h2 => ?_) fun _ => by
      rw [Nat.add_sub_cancel, c0]; decide
    have : m = u + 1 ∨ m = u + 2 ∨ m = u + 3 ∨ m = u + 4 ∨ m = u + 5 ∨ m = u + 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [c1, c2, c3, c4, c5, c6] <;> decide
  have b3 : backWhile S isWs S.size u = t + 1 := by
    refine backWhile_to _ _ hle (by omega) (fun m h1 h2 => ?_) fun _ => by
      rw [Nat.add_sub_cancel, cpAt_some hb]; decide
    exact Pkg02Markup01.wsAt_iff.mp (hw.2.1 m h1 h2)
  have hl2 : (cpAt S (u + n - 1) == 123) = false := by simpa using hlast.2
  unfold tagAt
  simp only [b1, b2, hl2, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_sub_cancel, c0]
  simp [b3, cpAt_some hb, c0]

theorem skip_attach (hw : WsRun S (t + 1) u) : skipWsFrom S S.size (t + 1) = u := skipWs_eq hw

/-! ## Frames -/

theorem find_none {l : Stk} {B : List Nat} (h : ∀ f ∈ l, f.1 ∈ B) {g : Nat × Nat → Bool}
    (hg : ∀ m ∈ B, ∀ p, g (m, p) = false) : l.find? g = none := by
  rw [List.find?_eq_none]
  intro f hf
  rw [hg f.1 (h f hf) f.2]; simp

theorem any_none {l : Stk} {B : List Nat} (h : ∀ f ∈ l, f.1 ∈ B) {g : Nat × Nat → Bool}
    (hg : ∀ m ∈ B, ∀ p, g (m, p) = false) : l.any g = false := by
  rw [List.any_eq_false]
  intro f hf
  rw [hg f.1 (h f hf) f.2]; simp

/-! ## `{@attach` where a node is read -/

/-- The shape of the farthest failures when a node begins with `{@attach` at `t` (attach.fragment):
    the literal of one of the special tags `@render`, `@html`, `@const` and `@debug`, of which only
    the `@` is there. -/
def FragFail (t : Nat) (fs : Stk) (ex : Expected) : Prop :=
  ∃ k cs rest, k ∈ [89, 90, 91, 93] ∧ ex = .lit (64 :: cs) 1 ∧ fs = (k, t) :: (86, t) :: (16, t) :: rest

/-- The frames of such a failure. -/
def fragNTs : List Nat := [89, 90, 91, 93, 86] ++ nodeNTs

section frag
variable (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kAttach u = true)
include hb hw hl

theorem frag_tagCode (hk : ∀ f ∈ fs, f.1 ∈ fragNTs) : tagCode S (u + 1) ⟨ex, fs⟩ = some "expected_tag" := by
  obtain ⟨c0, c1, -⟩ := attach_cp hl
  unfold tagCode
  rw [tagAt_attach hb hw hl (Nat.le_refl 1) (by omega)]
  have h1 : (fs.any fun f => decide (f.2 ≤ t) && (f.1 == NT.AttributeValue || f.1 == NT.RegularElementTextareaContent)) = false :=
    any_none hk fun m hm p => by
      have := (by decide : ∀ m ∈ fragNTs, (m == NT.AttributeValue || m == NT.RegularElementTextareaContent) = false) m hm
      simp only [this, Bool.and_false]
  have h2 : ((fs.filter fun f => decide (f.2 < t)).any fun f => startTagParts.contains f.1) = false :=
    any_none (fun f hf => hk f (List.mem_filter.mp hf).1) fun m hm _ =>
      (by decide : ∀ m ∈ fragNTs, startTagParts.contains m = false) m hm
  simp only [h1, h2, c0, Bool.false_eq_true, ite_false]
  simp [hasAt, c1]

theorem frag_specific (hk : ∀ f ∈ fs, f.1 ∈ fragNTs) (hf : FragFail t fs ex) :
    specificCode S X (u + 1) ⟨ex, fs⟩ = some "expected_tag" := by
  obtain ⟨c0, c1, -⟩ := attach_cp hl
  have hsz := attach_size hl
  have ht := frag_tagCode (ex := ex) hb hw hl hk
  have nf : ∀ m, m ∉ fragNTs → fs.find? (fun f => f.1 == m) = none := fun m hm =>
    find_none hk fun m' hm' _ => by simp only [beq_eq_false_iff_ne]; rintro rfl; exact hm hm'
  have hn : ¬ S.size ≤ u + 1 := by omega
  have hbw : backWhile S isWs S.size (u + 1) = u + 1 :=
    backWhile_to _ _ (Nat.le_refl _) (by omega) (fun m h1 h2 => by omega) fun _ => by
      rw [Nat.add_sub_cancel, c0]; decide
  obtain ⟨k, cs, rest, hk4, rfl, rfl⟩ := hf
  unfold specificCode
  simp only [ge_iff_le, hn, ite_false,
    nf NT.CssNth (by decide), nf NT.CssComplexSelector (by decide), nf NT.CssPseudoComplexSelector (by decide),
    nf NT.CssPercentage (by decide), nf NT.CssSelectorList (by decide), nf NT.CssPseudoArguments (by decide),
    nf NT.CssValueItem (by decide), nf NT.CssIdentifier (by decide), nf NT.StartTagItem (by decide),
    nf NT.Attribute (by decide), nf NT.ComponentStaticAttribute (by decide), nf NT.Css (by decide),
    nf NT.EndTag (by decide), hbw, Nat.add_sub_cancel, c0, c1]
  have h0 : (Expected.lit (64 :: cs) 1 == Expected.notMatched) = false := rfl
  simpa [h0] using ht

end frag

/-! ## `{@attach` without white space after it -/

/-- The shape of the farthest failure when an item of a start tag begins with `{@attach` at `q` and no
    white space follows (attach.whitespace): `__` of the attach tag, in a start tag that begins at
    `n`, before the item. -/
def SpaceFail (q pm : Nat) (fs : Stk) (ex : Expected) : Prop :=
  ∃ n rest, n < q ∧ ex = .cls ∧ fs = (1, pm) :: (110, q) :: (56, q) :: (55, n) :: rest

/-- The frames of such a failure. -/
def spaceNTs : List Nat := [1, 110, 56] ++ tagNTs

section space
variable (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kAttach u = true)
include hb hw hl

theorem space_tagCode (hk : ∀ f ∈ fs, f.1 ∈ spaceNTs) (hf : SpaceFail t (u + 7) fs ex) :
    tagCode S (u + 7) ⟨ex, fs⟩ = none := by
  unfold tagCode
  rw [tagAt_attach hb hw hl (by omega) (Nat.le_refl 7)]
  have h1 : (fs.any fun f => decide (f.2 ≤ t) && (f.1 == NT.AttributeValue || f.1 == NT.RegularElementTextareaContent)) = false :=
    any_none hk fun m hm p => by
      have := (by decide : ∀ m ∈ spaceNTs, (m == NT.AttributeValue || m == NT.RegularElementTextareaContent) = false) m hm
      simp only [this, Bool.and_false]
  have h2 : ((fs.filter fun f => decide (f.2 < t)).any fun f => startTagParts.contains f.1) = true := by
    obtain ⟨n, rest, hn, -, rfl⟩ := hf
    exact List.any_eq_true.mpr ⟨(55, n), List.mem_filter.mpr ⟨by simp, by simpa using hn⟩, rfl⟩
  simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]

theorem space_specific (hk : ∀ f ∈ fs, f.1 ∈ spaceNTs) (hf : SpaceFail t (u + 7) fs ex) (hlt : u + 7 < S.size) :
    specificCode S X (u + 7) ⟨ex, fs⟩ = none := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := attach_cp hl
  have ht := space_tagCode (ex := ex) hb hw hl hk hf
  have nf : ∀ m, m ∉ spaceNTs → fs.find? (fun f => f.1 == m) = none := fun m hm =>
    find_none hk fun m' hm' _ => by simp only [beq_eq_false_iff_ne]; rintro rfl; exact hm hm'
  have hn : ¬ S.size ≤ u + 7 := by omega
  have hbw : backWhile S isWs S.size (u + 7) = u + 7 :=
    backWhile_to _ _ (Nat.le_refl _) (by omega) (fun m h1 h2 => by omega) fun _ => by
      rw [show u + 7 - 1 = u + 6 by omega, c6]; decide
  have h56 : fs.find? (fun f => f.1 == NT.StartTagItem) = some (56, t) := by
    obtain ⟨n, rest, hn, -, rfl⟩ := hf; rfl
  have hhead : (fs.map (·.1)).head? = some 1 := by obtain ⟨n, rest, hn, -, rfl⟩ := hf; rfl
  have hex : ex = .cls := by obtain ⟨n, rest, hn, h, rfl⟩ := hf; exact h
  subst hex
  have h0 : (Expected.cls == Expected.notMatched) = false := rfl
  unfold specificCode
  simp only [ge_iff_le, hn, ite_false, h0, hhead,
    nf NT.CssNth (by decide), nf NT.CssComplexSelector (by decide), nf NT.CssPseudoComplexSelector (by decide),
    nf NT.CssPercentage (by decide), nf NT.CssSelectorList (by decide), nf NT.CssPseudoArguments (by decide),
    nf NT.CssValueItem (by decide), nf NT.CssIdentifier (by decide), h56,
    nf NT.Attribute (by decide), nf NT.ComponentStaticAttribute (by decide), nf NT.Css (by decide),
    nf NT.EndTag (by decide), hbw, show u + 7 - 1 = u + 6 by omega, c6, show u + 7 - 2 = u + 5 by omega, c5]
  simp [skip_attach hw, cpAt_some hb, ht, guard]

omit hb hw hl in
theorem space_default (hk : ∀ f ∈ fs, f.1 ∈ spaceNTs) (hf : SpaceFail t (u + 7) fs ex) :
    defaultCode S X ts (u + 7) true ⟨ex, fs⟩ = some "expected_whitespace" := by
  have nf : ∀ m, m ∉ spaceNTs → fs.find? (fun f => f.1 == m) = none := fun m hm =>
    find_none hk fun m' hm' _ => by simp only [beq_eq_false_iff_ne]; rintro rfl; exact hm hm'
  have h3 := nf NT.IdentifierStart (by decide)
  obtain ⟨n, rest, hn, rfl, rfl⟩ := hf
  unfold defaultCode
  simp only [h3]
  simp [NT.RequiredWhiteSpace]

end space

/-! ## The classifiers -/

/-- At a tag with the marker `@`, no rule of a continuation tag applies (each.continuation-invalid,
    if.else-duplicate). -/
theorem no_cont (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kAttach u = true)
    (h1 : 1 ≤ n) (h7 : n ≤ 7) (x : Failure) : contContext S (u + n) x = none := by
  obtain ⟨c0, -⟩ := attach_cp hl
  unfold contContext
  rw [tagAt_attach hb hw hl h1 h7]
  simp [c0]

theorem findSome_first {α : Type} {f : α → Option String} {l : List α} {c : String} (hl : l ≠ [])
    (h : ∀ x ∈ l, f x = some c) : l.findSome? f = some c := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => rw [List.findSome?_cons, h a List.mem_cons_self]

/-- `Int.classifyInt` where no failure is in a style sheet and every failure has the same code
    (sec-grammar-notation-syntax-errors). -/
theorem int_code {fl : FarthestL} {c : String} (hd : Int.declCodeInt S X D fl.decls = none)
    (hne : fl.fails ≠ []) (hcss : ∀ y ∈ fl.fails, ∀ f ∈ y.fail.stack, f.1 ≠ NT.Css)
    (hco : ∀ y ∈ fl.fails, contContext S fl.pos y.fail = none) (hc : c ≠ "element_invalid_closing_tag")
    (h : (∀ y ∈ fl.fails, specificCode S X fl.pos y.fail = some c) ∨
      ((∀ y ∈ fl.fails, specificCode S X fl.pos y.fail = none) ∧
        ∀ y ∈ fl.fails, defaultCode S X ts fl.pos true y.fail = some c)) :
    Int.classifyInt S X ts D fl = c := by
  have h1 : cssEof S fl.toFarthest = none := by
    unfold cssEof
    have : (fl.toFarthest.fails.any fun x => x.stack.any fun f => f.1 == NT.Css) = false := by
      rw [List.any_eq_false]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [Bool.not_eq_true, List.any_eq_false]
      intro f hf
      simpa using hcss y hy f hf
    simp only [this, Bool.not_false, Bool.or_true, ite_true]
  have h2 : fl.fails.findSome? (fun x => Int.contPrecedence S X fl.pos x.fail) = none := by
    rw [List.findSome?_eq_none_iff]
    intro y hy
    unfold Int.contPrecedence
    rw [hco y hy]
  have h3 : ∀ y ∈ fl.fails, ∀ o, fixCont S fl.pos y.fail o = o := by
    intro y hy o
    unfold fixCont
    rw [hco y hy]
  unfold Int.classifyInt
  simp only [hd, h1, h2]
  unfold Int.classifyRest
  simp only [h1]
  have h4 : ∀ y : FailureL, refineAuto S fl.pos y c = c := by
    intro y; unfold refineAuto; simp [hc]
  rcases h with h | ⟨h, h'⟩
  · have : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail
        (specificCode S X fl.toFarthest.pos x.fail)).map (refineAuto S fl.toFarthest.pos x)) = some c := by
      refine findSome_first hne fun y hy => ?_
      show (fixCont S fl.pos y.fail (specificCode S X fl.pos y.fail)).map (refineAuto S fl.pos y) = some c
      rw [h3 y hy, h y hy, Option.map_some, h4 y]
    rw [this]
  · have : fl.fails.findSome? (fun x => (fixCont S fl.toFarthest.pos x.fail
        (specificCode S X fl.toFarthest.pos x.fail)).map (refineAuto S fl.toFarthest.pos x)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y hy
      show (fixCont S fl.pos y.fail (specificCode S X fl.pos y.fail)).map (refineAuto S fl.pos y) = none
      rw [h3 y hy, h y hy]; rfl
    rw [this]
    have h5 : fl.toFarthest.fails.findSome? (defaultCode S X ts fl.toFarthest.pos true) = some c := by
      refine findSome_first (by simpa [FarthestL.toFarthest] using hne) fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h' y hy
    simp only [h5]

/-! ## The rules of chapter 02 -/

open SvelteSyntax.Pkg02Markup01 in
/-- The rules of chapter 02 that do not apply to a failure at `p`, after a code point `c` of
    `@attach`, with one of the shapes of this file. -/
theorem rules_none (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kAttach u = true)
    (hn : n = 1 ∨ n = 7) {y : FailureL}
    (h : (FragFail t y.fail.stack y.fail.expected ∧ ∀ f ∈ y.fail.stack, f.1 ∈ fragNTs) ∨
      (SpaceFail t (u + n) y.fail.stack y.fail.expected ∧ ∃ n rest, y.fail.stack = (1, u + 7) :: (110, t) :: (56, t) :: (55, n) :: rest ∧
        ∀ f ∈ rest, f.1 ∈ tagNTs)) (hp : n = 1 ∨ u + 7 ≤ S.size) :
    ∀ r ∈ (rules S X (u + n)).take 15, r y = none := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := attach_cp hl
  have hprev : cpAt S (u + n - 1) ≠ 123 ∧ cpAt S (u + n - 1) ≠ 60 ∧ cpAt S (u + n - 1) ≠ 47 := by
    rcases hn with rfl | rfl
    · rw [Nat.add_sub_cancel, c0]; decide
    · rw [show u + 7 - 1 = u + 6 by omega, c6]; decide
  obtain ⟨p1, p2, p3⟩ := hprev
  have hmem : ∀ f ∈ y.fail.stack, f.1 ∈ [89, 90, 91, 93, 86, 1, 110, 56, 55] ++ nodeNTs := by
    rcases h with ⟨-, h⟩ | ⟨-, m, rest, h, h'⟩
    · intro f hf
      exact (by decide : ∀ k ∈ fragNTs, k ∈ [89, 90, 91, 93, 86, 1, 110, 56, 55] ++ nodeNTs) _ (h f hf)
    · rw [h]; intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | rfl | rfl | hf
      · show 1 ∈ _; decide
      · show 110 ∈ _; decide
      · show 56 ∈ _; decide
      · show 55 ∈ _; decide
      · exact (by decide : ∀ k ∈ tagNTs, k ∈ [89, 90, 91, 93, 86, 1, 110, 56, 55] ++ nodeNTs) _ (h' f hf)
  have nin : ∀ m p, m ∉ [89, 90, 91, 93, 86, 1, 110, 56, 55] ++ nodeNTs → inside m p y.fail = false := by
    intro m p hm
    unfold inside
    rw [List.contains_eq_mem, decide_eq_false_iff_not]
    exact fun h => hm (hmem _ h)
  -- the head of the stack and what was expected
  have hhead : ∃ k s k' s' r, y.fail.stack = (k, s) :: (k', s') :: r ∧ k ∈ [89, 90, 91, 93, 1] ∧
      (y.fail.expected = .cls ∨ ∃ cs, y.fail.expected = .lit (64 :: cs) 1) := by
    rcases h with ⟨⟨k, cs, rest, h1, h2, h3⟩, -⟩ | ⟨⟨m, rest, h1, h2, h3⟩, -⟩
    · exact ⟨k, t, 86, t, _, h3, (by decide : ∀ k ∈ [89, 90, 91, 93], k ∈ [89, 90, 91, 93, 1]) k h1, .inr ⟨cs, h2⟩⟩
    · exact ⟨1, _, _, _, _, h3, by decide, .inl h2⟩
  obtain ⟨k, s, k', s', r, hst, hk, hex⟩ := hhead
  have hkn := fun (P : Nat → Prop) [DecidablePred P] (h : ∀ k ∈ [89, 90, 91, 93, 1], P k) => h k hk
  intro r hr
  simp only [rules, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hcm : commentAt S y.fail = none := by
    unfold commentAt
    rw [hst]
    simp [hkn (fun k => (k == NT.Comment) = false) (by decide)]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [commentRule, hcm]
  · simp [commentStartRule, hcm]
  · simp [placementRule, p1]
  · unfold braceRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
    simp
  · unfold expressionRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
  · unfold commentTagRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
    simp
  · unfold reservedRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
  · -- the item at the tag has `@attach`
    unfold shorthandRule
    have : (y.fail.stack.any fun f => f.1 == NT.StartTagItem && emptyShorthandAt S X f.2) = false := by
      rcases h with ⟨-, h⟩ | ⟨-, m, rest, h, h'⟩
      · refine any_none h fun m hm p => ?_
        simp [(by decide : ∀ m ∈ fragNTs, (m == NT.StartTagItem) = false) m hm]
      · have hr : (rest.any fun f => f.1 == NT.StartTagItem && emptyShorthandAt S X f.2) = false :=
          any_none h' fun m hm p => by
            simp [(by decide : ∀ m ∈ tagNTs, (m == NT.StartTagItem) = false) m hm]
        have he : emptyShorthandAt S X t = false := by
          have : hasAt S u "@attach" = true := by
            rw [Pkg09ControlFlow01.hasAt_litAt _ (by decide)]; exact hl
          simp [emptyShorthandAt, afterWs, skip_attach hw, this]
        rw [h]
        simp only [List.any_cons, hr, he]
        rfl
    rw [this]; rfl
  · unfold slashRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
    simp
  · simp [valueRule, nin NT.AttributeValue _ (by decide)]
  · unfold quoteRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
  · unfold startTagEndRule; rw [hst]
    rcases hex with h | ⟨cs, h⟩ <;> rw [h]
    simp
  · simp [nameRule, p2]
  · unfold endTagRule endTagOf
    have : (y.fail.stack.find? fun f => (f.1 == NT.EndTag || (f.1 == NT.Node && f.2 + 1 == u + n)) &&
        cpAt S f.2 == 60 && cpAt S (f.2 + 1) == 47) = none := by
      rw [List.find?_eq_none]
      intro f hf
      have h1 := (by decide : ∀ k ∈ [89, 90, 91, 93, 86, 1, 110, 56, 55] ++ nodeNTs, (k == NT.EndTag) = false) _ (hmem f hf)
      rw [h1]
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, not_and]
      rintro ⟨⟨-, h2⟩, h3⟩
      rw [show f.2 = u + n - 1 by omega] at h3
      exact absurd h3 p2
    rw [this]; rfl
  · unfold blockTagRule
    rw [tagAt_attach hb hw hl (by omega) (by omega)]
    simp [c0]

/-! ## From the failures to the codes -/

open SvelteSyntax.Pkg09ControlFlow01 (Around Outside Answers RootDead syntaxErrorBlk classifyBlk classifyBlk_eq_int
  tagWeak inCommentTag readTag content_not_tag)

/-- The classifiers of this model give the code `c` at the position `p` (sec-grammar-notation-syntax-errors):
    that of chapters 02 and 14 (`syntax-code`), the one of the syntax tree (`ast`), and that of the
    blocks (`ast-blocks`). The retry of notation.syntax-error.ts-retry does not apply to `c`. -/
structure Coded (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (c : String) (p : Nat) : Prop where
  markup : Pkg02Markup01.syntaxCode S X XTs D = some c
  int : ∃ e, Int.syntaxErrorInt S X XTs D = some e ∧ e.pos = p ∧ e.code = c
  blk : ∃ e, syntaxErrorBlk S X XTs D = some e ∧ e.pos = p ∧ e.code = c

theorem blk_quiet {y : FailureL} (hs : Around p y.fail.stack) (hx : y.fail.expected ≠ .notMatched) (hp : p < S.size) :
    Pkg09ControlFlow01.blockCode S X ts p y.fail = none ∧ tagWeak S p y.fail = none ∧
      inCommentTag S p y.fail = false := by
  have h3 : Pkg09ControlFlow01.eofInClause S p y.fail = false := by
    unfold Pkg09ControlFlow01.eofInClause
    have : ¬ S.size ≤ p := by omega
    simp [this]
  refine ⟨hs.code (.inl hx), ?_, ?_⟩
  · unfold tagWeak
    rw [show Pkg09ControlFlow01.inTag S p y.fail = false from hs.outside.inTag, h3]; rfl
  · unfold inCommentTag
    cases hr : readTag y.fail.stack with
    | none => rfl
    | some f => obtain ⟨-, h, -⟩ := content_not_tag (hs.outside _ hr); simp only [h, Bool.false_and]

/-- From the classification of the failures to the codes. -/
theorem coded_of {XTs : Option Ext} {r : ResL} {fl : FarthestL} {c : String}
    (hrun : runL S X (fuel S.size) = (some r, fl)) (hacc : acceptedL S.size (some r) = false)
    (hc : c ≠ "expected_token" ∧ c ≠ "js_parse_error") (hpos : fl.pos = p) (hp : p < S.size)
    (hd : Int.declCodeInt S X D fl.decls = none)
    (hs : ∀ y ∈ fl.fails, Around p y.fail.stack ∧ y.fail.expected ≠ .notMatched)
    (h2 : Pkg02Markup01.markupCode S X fl.pos fl.fails = none)
    (hi : Int.classifyInt S X XTs.isNone D fl = c) : Coded S X XTs D c p := by
  have hts : ∀ n, tsRetry S X XTs n c = c := fun n => Pkg09ControlFlow01.tsRetry_other n hc.1 hc.2
  refine ⟨?_, ⟨_, by unfold Int.syntaxErrorInt Int.syntaxErrorIntWith; rw [hrun]; simp only [hacc, Bool.false_eq_true, ite_false]; rfl,
      hpos, by simp only [hi, hts]⟩,
    ⟨_, by unfold syntaxErrorBlk Pkg09ControlFlow01.syntaxErrorBlkWith; rw [hrun]; simp only [hacc, Bool.false_eq_true, ite_false]; rfl, hpos, ?_⟩⟩
  · unfold Pkg02Markup01.syntaxCode Pkg02Markup01.syntaxCodeWith
    rw [hrun]
    simp only [hacc, Bool.false_and, Bool.false_eq_true, ite_false]
    unfold Pkg02Markup01.classifyMarkup
    simp only [hd, h2, hi, hts]
  · simp only
    rw [classifyBlk_eq_int S X XTs.isNone D fl (fun y hy => by
      rw [hpos]; exact blk_quiet (hs y hy).1 (hs y hy).2 hp), hi, hts]

/-- **The code of attach.fragment**, from the failures of the source text: when the farthest ones are
    those of `FragFail`, the code is `expected_tag`, at the code point after `@`. -/
theorem frag_code {XTs : Option Ext} (hA : Answers S X) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hl : litAt S false kAttach u = true)
    (x : RootDead S X (StopAt S X D (u + 1) fun fs ex => FragFail t fs ex ∧ Around (u + 1) fs)
      (fun fs p ex => p = u + 1 ∧ FragFail t fs ex ∧ Around (u + 1) fs)) :
    Coded S X XTs D "expected_tag" (u + 1) := by
  obtain ⟨r, fl, hrun, hacc, hpos, hne, hall, hd⟩ := run_stop hA x
  have hsz := attach_size hl
  have hk : ∀ y ∈ fl.fails, ∀ f ∈ y.fail.stack, f.1 ∈ fragNTs := by
    intro y hy
    obtain ⟨⟨⟨k, cs, rest, h1, h2, h3⟩, -⟩, h4⟩ := hall y hy
    have hr := h4 nodeNTs node_up [(k, t), (86, t)] (16, t) rest h3 (show 16 ∈ nodeNTs by decide)
    rw [h3]
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hf
    · exact (by decide : ∀ k ∈ [89, 90, 91, 93], k ∈ fragNTs) k h1
    · show 86 ∈ _; decide
    · show 16 ∈ _; decide
    · exact List.mem_append_right _ (hr f hf)
  refine coded_of hrun hacc (by decide) hpos (by omega) hd (fun y hy => ?_) ?_ ?_
  · obtain ⟨⟨⟨k, cs, rest, h1, h2, h3⟩, h5⟩, -⟩ := hall y hy
    exact ⟨h5, by rw [h2]; simp⟩
  · unfold Pkg02Markup01.markupCode
    rw [List.findSome?_eq_none_iff]
    intro r hr
    rw [List.findSome?_eq_none_iff]
    intro y hy
    rw [hpos] at hr
    have h15 := rules_none (X := X) hb hw hl (.inl rfl) (.inl ⟨(hall y hy).1.1, hk y hy⟩) (.inl rfl)
    rw [← List.take_append_drop 15 (Pkg02Markup01.rules S X (u + 1))] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h15 r hr
    · have hn : ¬ S.size ≤ u + 1 := by omega
      simp only [Pkg02Markup01.rules, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · unfold Pkg02Markup01.attachSpaceRule; split <;> simp [hn]
      · simp [Pkg02Markup01.startTagEofRule, hn]
      · simp [Pkg02Markup01.textareaRule, hn]
      · unfold Pkg02Markup01.rawTextRule; split <;> simp [hn]
      · simp [Pkg02Markup01.elementOpenRule, hn]
      · simp [Pkg02Markup01.blockOpenRule, hn]
  · refine int_code hd hne (fun y hy f hf h => ?_) (fun y _ => hpos ▸ no_cont hb hw hl (Nat.le_refl 1) (by omega) _)
      (by decide) (.inl fun y hy => ?_)
    · exact (by decide : ∀ k ∈ fragNTs, k ≠ NT.Css) _ (hk y hy f hf) h
    · rw [hpos]
      exact frag_specific hb hw hl (hk y hy) (hall y hy).1.1

/-- **The code of attach.whitespace**, from the failures of the source text: when the farthest ones are
    those of `SpaceFail`, the code of chapter 02 is `expected_whitespace`; and before the end of the
    source text the other classifiers give it too. -/
theorem space_code {XTs : Option Ext} (hA : Answers S X) (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hl : litAt S false kAttach u = true)
    (x : RootDead S X (StopAt S X D (u + 7) fun fs ex => SpaceFail t (u + 7) fs ex ∧ Around (u + 7) fs)
      (fun fs p ex => p = u + 7 ∧ SpaceFail t (u + 7) fs ex ∧ Around (u + 7) fs)) :
    Pkg02Markup01.syntaxCode S X XTs D = some "expected_whitespace" ∧
      (u + 7 < S.size → Coded S X XTs D "expected_whitespace" (u + 7)) := by
  obtain ⟨r, fl, hrun, hacc, hpos, hne, hall, hd⟩ := run_stop hA x
  have hsz := attach_size hl
  have hsh : ∀ y ∈ fl.fails, ∃ n rest, y.fail.stack = (1, u + 7) :: (110, t) :: (56, t) :: (55, n) :: rest ∧
      ∀ f ∈ rest, f.1 ∈ tagNTs := by
    intro y hy
    obtain ⟨⟨⟨n, rest, -, h2, h3⟩, -⟩, h4⟩ := hall y hy
    exact ⟨n, rest, h3, h4 tagNTs tag_up [(1, u + 7), (110, t), (56, t)] (55, n) rest h3 (show 55 ∈ tagNTs by decide)⟩
  have hk : ∀ y ∈ fl.fails, ∀ f ∈ y.fail.stack, f.1 ∈ spaceNTs := by
    intro y hy
    obtain ⟨n, rest, h3, hr⟩ := hsh y hy
    rw [h3]
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | rfl | hf
    · show 1 ∈ _; decide
    · show 110 ∈ _; decide
    · show 56 ∈ _; decide
    · show 55 ∈ _; decide
    · exact List.mem_append_right _ (hr f hf)
  have h15 : ∀ y ∈ fl.fails, ∀ r ∈ (Pkg02Markup01.rules S X (u + 7)).take 15, r y = none := fun y hy =>
    rules_none (X := X) hb hw hl (.inr rfl) (.inr ⟨(hall y hy).1.1, hsh y hy⟩) (.inr hsz)
  have mid : u + 7 < S.size → Coded S X XTs D "expected_whitespace" (u + 7) := by
    intro hlt
    refine coded_of hrun hacc (by decide) hpos hlt hd (fun y hy => ?_) ?_ ?_
    · obtain ⟨⟨⟨n, rest, -, h2, h3⟩, h5⟩, -⟩ := hall y hy
      exact ⟨h5, by rw [h2]; simp⟩
    · unfold Pkg02Markup01.markupCode
      rw [List.findSome?_eq_none_iff]
      intro r hr
      rw [List.findSome?_eq_none_iff]
      intro y hy
      rw [hpos] at hr
      rw [← List.take_append_drop 15 (Pkg02Markup01.rules S X (u + 7))] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h15 y hy r hr
      · have hn : ¬ S.size ≤ u + 7 := by omega
        simp only [Pkg02Markup01.rules, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · unfold Pkg02Markup01.attachSpaceRule; split <;> simp [hn]
        · simp [Pkg02Markup01.startTagEofRule, hn]
        · simp [Pkg02Markup01.textareaRule, hn]
        · unfold Pkg02Markup01.rawTextRule; split <;> simp [hn]
        · simp [Pkg02Markup01.elementOpenRule, hn]
        · simp [Pkg02Markup01.blockOpenRule, hn]
    · refine int_code hd hne (fun y hy f hf h => ?_) (fun y _ => hpos ▸ no_cont hb hw hl (by omega) (Nat.le_refl 7) _)
        (by decide) (.inr ⟨fun y hy => ?_, fun y hy => ?_⟩)
      · exact (by decide : ∀ k ∈ spaceNTs, k ≠ NT.Css) _ (hk y hy f hf) h
      · rw [hpos]; exact space_specific hb hw hl (hk y hy) (hall y hy).1.1 hlt
      · rw [hpos]; exact space_default (hk y hy) (hall y hy).1.1
  refine ⟨?_, mid⟩
  by_cases hlt : u + 7 < S.size
  · exact (mid hlt).markup
  · -- the end of the source text: `attachSpaceRule`
    have hend : S.size ≤ u + 7 := by omega
    have hm : Pkg02Markup01.markupCode S X fl.pos fl.fails = some "expected_whitespace" := by
      unfold Pkg02Markup01.markupCode
      rw [hpos, ← List.take_append_drop 15 (Pkg02Markup01.rules S X (u + 7)), List.findSome?_append]
      rw [List.findSome?_eq_none_iff.mpr fun r hr => List.findSome?_eq_none_iff.mpr fun y hy => h15 y hy r hr]
      simp only [Pkg02Markup01.rules, List.drop_succ_cons, List.drop_zero, Option.none_or]
      rw [List.findSome?_cons, findSome_first (c := "expected_whitespace") hne fun y hy => ?_]
      obtain ⟨n, rest, h3, -⟩ := hsh y hy
      unfold Pkg02Markup01.attachSpaceRule
      rw [h3]
      simp [hend, NT.RequiredWhiteSpace, NT.AttachTag]
    unfold Pkg02Markup01.syntaxCode Pkg02Markup01.syntaxCodeWith
    rw [hrun]
    simp only [hacc, Bool.false_and, Bool.false_eq_true, ite_false]
    unfold Pkg02Markup01.classifyMarkup
    simp only [hd, hm]
    rw [Pkg09ControlFlow01.tsRetry_other _ (by decide) (by decide)]

end SvelteSyntax.Pkg14ElementDirectives02
