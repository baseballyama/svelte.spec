/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **the text after an element**
  (notation.tests.whitespace-insignificant, sec-closed-by-end-tag). An element without an end tag ends
  before the end tag of an enclosing element, and a warning names that end tag. `gd` and `foll` compute
  from the grammar that the text after each element, if it starts with `</`, goes on with a name, an
  optional run of white space and `>`. So the name that the warning gives does not depend on the run.
-/
import SvelteSyntax.Pkg00Front16Flat

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-! ## Tokens with their code points -/

mutual
/-- The tokens of an item (sec-white-space-syntax): `none` is a run. -/
def cT : Item → List (Option Nat)
  | .char c => [some c]
  | .ws => [none]
  | .ext _ l => l.map some
  | .node _ is => cIs is
/-- `cT` for a list of items. -/
def cIs : List Item → List (Option Nat)
  | [] => []
  | i :: is => cT i ++ cIs is
end

theorem cIs_append : ∀ a b : List Item, cIs (a ++ b) = cIs a ++ cIs b
  | [], _ => rfl
  | x :: a, b => by simp only [List.cons_append, cIs, cIs_append a b, List.append_assoc]

theorem cIs_chars : ∀ l : List Nat, cIs (l.map .char) = l.map some
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, cIs, cT, cIs_chars l]; rfl

/-- After `</`: the code points of a name, then `>` or a run and `>` (sec-closed-by-end-tag). -/
def Tl : List (Option Nat) → Prop
  | [] => True
  | some c :: r => c = 62 ∨ Tl r
  | none :: r => r.head? = some (some 62)

/-- No run is at the start of the tokens or after a `<` at the start, and if the tokens start with `</`,
    what follows is the rest of an end tag (sec-closed-by-end-tag). -/
def Gd (B : List (Option Nat)) : Prop :=
  B.head? ≠ some none ∧ ∀ r, B = some 60 :: r → r.head? ≠ some none ∧ ∀ r', r = some 47 :: r' → Tl r'

theorem Tl_chars {U : List (Option Nat)} (h : Tl U) : ∀ l : List Nat, Tl (l.map some ++ U)
  | [] => h
  | _ :: l => .inr (Tl_chars h l)

theorem Tl_gt {U : List (Option Nat)} : ∀ l : List Nat, 62 ∈ l → Tl (l.map some ++ U)
  | c :: l, h => by
    rcases List.mem_cons.mp h with h | h
    · exact .inl h.symm
    · exact .inr (Tl_gt l h)

/-- The code points `l` are the tokens `B` with a text for each run (notation.ws.optional). -/
def Real : List Nat → List (Option Nat) → Prop
  | l, [] => l = []
  | l, some c :: B => ∃ l', l = c :: l' ∧ Real l' B
  | l, none :: B => ∃ w l', l = w ++ l' ∧ (∀ c ∈ w, isWs c = true) ∧ Real l' B

theorem Real_chars {l' : List Nat} {B : List (Option Nat)} (h : Real l' B) :
    ∀ l : List Nat, Real (l ++ l') (l.map some ++ B)
  | [] => h
  | _ :: l => ⟨_, rfl, Real_chars h l⟩

/-- **The name of an end tag does not depend on the white space** (sec-closed-by-end-tag). -/
theorem name_eq {p : Nat → Bool} (hw : ∀ c, isWs c = true → p c = false) (hg : p 62 = false) :
    ∀ {r : List (Option Nat)} {l₁ l₂ : List Nat}, Tl r → Real l₁ r → Real l₂ r →
      l₁.takeWhile p = l₂.takeWhile p := by
  have go : ∀ {r : List (Option Nat)} {l : List Nat}, r.head? = some (some 62) → Real l r →
      ∀ w : List Nat, (∀ c ∈ w, isWs c = true) → (w ++ l).takeWhile p = [] := by
    intro r l h h' w hc
    cases w with
    | cons c w => simp [hw c (hc c (by simp))]
    | nil =>
      cases r with
      | nil => cases h
      | cons x r =>
        cases h
        obtain ⟨l', rfl, -⟩ := h'
        simp [hg]
  intro r
  induction r with
  | nil => rintro l₁ l₂ - rfl rfl; rfl
  | cons x r ih =>
    cases x with
    | none =>
      rintro l₁ l₂ h ⟨w, l, rfl, h1, h2⟩ ⟨w', l', rfl, h1', h2'⟩
      rw [go h h2 w h1, go h h2' w' h1']
    | some c =>
      rintro l₁ l₂ h ⟨l, rfl, h1⟩ ⟨l', rfl, h1'⟩
      rcases h with rfl | h
      · simp [hg]
      · simp only [List.takeWhile_cons, ih h h1 h1']

/-- The code points of the end tag that a text starts with (sec-closed-by-end-tag). -/
def nameOf (p : Nat → Bool) : List Nat → List Nat
  | 60 :: 47 :: l => l.takeWhile p
  | _ => []

/-- **The end tag after a position does not depend on the white space** (sec-closed-by-end-tag). -/
theorem nameOf_eq {p : Nat → Bool} (hw : ∀ c, isWs c = true → p c = false) (hg : p 62 = false)
    {B : List (Option Nat)} (h : Gd B) {l₁ l₂ : List Nat} (h₁ : Real l₁ B) (h₂ : Real l₂ B) :
    nameOf p l₁ = nameOf p l₂ := by
  cases B with
  | nil => cases h₁; cases h₂; rfl
  | cons x r =>
    cases x with
    | none => exact absurd rfl h.1
    | some c =>
      obtain ⟨k₁, rfl, h₁⟩ := h₁
      obtain ⟨k₂, rfl, h₂⟩ := h₂
      by_cases hc : c = 60
      · subst hc
        obtain ⟨g1, g2⟩ := h.2 r rfl
        cases r with
        | nil => cases h₁; cases h₂; rfl
        | cons y r =>
          cases y with
          | none => exact absurd rfl g1
          | some d =>
            obtain ⟨k₁, rfl, h₁⟩ := h₁
            obtain ⟨k₂, rfl, h₂⟩ := h₂
            by_cases hd : d = 47
            · subst hd; exact name_eq hw hg (g2 r rfl) h₁ h₂
            · have : ∀ l, nameOf p (60 :: d :: l) = [] := by
                intro l; unfold nameOf; split
                · rename_i he; simp only [List.cons.injEq] at he; exact absurd he.2.1 hd
                · rfl
              rw [this, this]
      · have : ∀ l, nameOf p (c :: l) = [] := by
          intro l; unfold nameOf; split
          · rename_i he; simp only [List.cons.injEq] at he; exact absurd he.1 hc
          · rfl
        rw [this, this]

/-! ## The computation on the grammar -/

/-- `/`-free start: the first code point of each match is there and is not `/` (sec-tag-names). -/
def nx : Expr → Bool
  | .lit (c :: _) false => c != 47
  | .cls neg rs => inRanges 47 rs == neg
  | .capture _ e | .plus e => nx e
  | .seq (.not _) c | .seq (.and _) c => nx c
  | .seq a _ => nx a
  | .choice a b => nx a && nx b
  | .ref n => n == 22
  | _ => false
def isRun0 : Expr → Bool | .ref 0 => true | _ => false
def isGt : Expr → Bool | .lit (62 :: _) false | .seq (.lit (62 :: _) false) _ => true | _ => false
def isLt : Expr → Bool | .lit [60] false => true | _ => false
def isClose : Expr → Bool | .lit (60 :: 47 :: _) false => true | _ => false
/-- `Tl` for the tokens of a match, for the knowledge `b` that it holds after it. -/
def tl : Expr → Bool → Bool
  | .lit cps false, b => b || cps.contains 62
  | .backref _, b | .cls _ _, b | .any, b | .ext _, b => b
  | .seq a c, b => if isRun0 a then isGt c else tl a (tl c b)
  | .choice a c, b => tl a b && tl c b
  | .opt e, b => b && tl e b
  | _, _ => false
/-- The nonterminals with `Gd` after each match, and those with `Gd` if it holds after the match. -/
def goodA : List Nat := [5, 7, 9, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 27, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 57, 59, 61, 64, 65,
  66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99,
  102, 104, 107, 110, 111, 114, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136,
  137, 144, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 166, 167, 168, 169, 170, 172, 178, 179, 180, 181]
def goodB : List Nat := [5, 6, 7, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
  47, 48, 49, 50, 51, 52, 53, 54, 57, 59, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 85,
  86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 102, 104, 107, 110, 111, 114, 117, 118, 119, 120, 121, 122, 123,
  124, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 141, 144, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164,
  165, 166, 167, 168, 169, 170, 172, 178, 179, 180, 181]
/-- `Gd` for the tokens of a match, for the knowledge `b` that it holds after it. -/
def gd : Expr → Bool → Bool
  | .lit cps false, b => match cps with
    | [] => b
    | [60] => false
    | 60 :: d :: _ => d != 47
    | _ => true
  | .cls neg rs, _ => inRanges 60 rs == neg
  | .ref n, b => goodA.contains n || (b && goodB.contains n)
  | .capture _ e, b => gd e b
  | .seq a c, b => if isLt a then nx c else if isClose a then tl c false else gd a (gd c b)
  | .choice a c, b => gd a b && gd c b
  | .opt e, b | .star e, b => b && gd e true
  | .plus e, b => gd e (b && gd e true)
  | .and _, b | .not _, b => b
  | _, _ => false
/-- `Gd` holds after each match of the nonterminal `l` in a match of the expression. -/
def foll (l : Nat) : Expr → Bool → Bool
  | .ref n, b => n != l || b
  | .capture _ e, b | .opt e, b => foll l e b
  | .seq a c, b => foll l c b && foll l a (gd c b)
  | .choice a c, b => foll l a b && foll l c b
  | .star e, b | .plus e, b => foll l e (b && gd e true)
  | _, _ => true

/-- The constructs that contain elements (sec-fragments-syntax). -/
def inTree : List Nat := [6, 14, 15, 16, 21, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69,
  71, 75, 77, 79, 80, 82, 83, 87, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]

theorem good_table : (List.range grammar.rules.size).all (fun n =>
    (!goodA.contains n || gd ((grammar.rules[n]?).getD .any) false) &&
    (!goodB.contains n || gd ((grammar.rules[n]?).getD .any) true) && !(goodA ++ goodB).contains NT.OptionalWhiteSpace &&
      !(goodA ++ goodB).contains NT.RequiredWhiteSpace) = true := by decide +kernel
theorem foll_table : (List.range grammar.rules.size).all (fun p => inTree.all fun l =>
    foll l ((grammar.rules[p]?).getD .any) (inTree.contains p)) = true := by decide +kernel
theorem nx_rule : nx ((grammar.rules[22]?).getD .any) = true := by decide +kernel

theorem gd_mono : ∀ (e : Expr) (a b : Bool), (a = true → b = true) → gd e a = true → gd e b = true := by
  intro e
  induction e with
  | lit cps ci =>
    intro a b h
    cases ci
    · simp only [gd]; split <;> first | exact h | exact id
    · exact id
  | seq a c iha ihc =>
    intro x y h; simp only [gd]; split
    · exact id
    · split
      · exact id
      · exact fun h' => iha _ _ (ihc _ _ h) h'
  | choice a c iha ihc =>
    intro x y h; simp only [gd, Bool.and_eq_true]; exact fun h' => ⟨iha _ _ h h'.1, ihc _ _ h h'.2⟩
  | capture _ e ih => exact ih
  | opt e ih | star e ih => intro x y h; simp only [gd, Bool.and_eq_true]; exact fun h' => ⟨h h'.1, h'.2⟩
  | plus e ih =>
    intro x y h; simp only [gd]
    exact ih _ _ (by simp only [Bool.and_eq_true]; exact fun h' => ⟨h h'.1, h'.2⟩)
  | ref _ =>
    intro x y h; simp only [gd, Bool.or_eq_true, Bool.and_eq_true]
    exact fun h' => h'.imp id (fun h' => ⟨h h'.1, h'.2⟩)
  | cls => exact fun _ _ _ => id
  | and | not => exact fun x y h => h
  | _ => intro x y h h'; simp [gd] at h'

theorem good_rule {n : Nat} {b : Expr} (hb : visible.rules[n]? = some b) {q : Bool}
    (h : gd (.ref n) q = true) : gd b q = true := by
  have hb : grammar.rules[n]? = some b := hb
  have := List.all_eq_true.mp good_table n (List.mem_range.mpr (lt_of_getElem? hb))
  rw [hb] at this
  simp only [gd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.getD_some] at h this
  rcases h with h | ⟨rfl, h⟩
  · exact gd_mono _ _ _ (by simp) (this.1.1.1.resolve_left (by rw [h]; decide))
  · exact this.1.1.2.resolve_left (by rw [h]; decide)

/-! ## The computation is right -/

section
variable {S : Array Nat} {X : Ext}

/-- The tokens of a match of `S[i, j)` (sec-white-space-syntax). -/
def cL (S : Array Nat) (i j : Nat) (ts : Forest) : List (Option Nat) := cIs (items S i j ts)

theorem cL_nil (S : Array Nat) (i j : Nat) : cL S i j [] = (slice S i j).map some := cIs_chars _

theorem cL_append {xs ys : Forest} {i k j : Nat} (h : Tiled i xs k) (h' : Tiled k ys j) :
    cL S i j (xs ++ ys) = cL S i k xs ++ cL S k j ys := by
  rw [cL, items_append S h h', cIs_append]; rfl

theorem slice_self (S : Array Nat) (a : Nat) : slice S a a = [] := by
  apply List.ext_getElem?; intro k; rw [slice_get, ite_eq_right (by omega)]; rfl

theorem cL_node {n i j : Nat} {cs : Forest} :
    cL S i j [.node n i j cs] =
      if n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace then [none] else cL S i j cs := by
  simp only [cL, items, itemT, PNode.start, PNode.stop, slice_self, List.map_nil, List.nil_append]
  split <;> simp [cIs, cT]

theorem slice_one {i : Nat} {c : Nat} (h : S[i]? = some c) : slice S i (i + 1) = [c] := by
  apply List.ext_getElem?; intro k; rw [slice_get]
  cases k with
  | zero => simp [h]
  | succ k => rw [ite_eq_right (by omega)]; rfl

theorem cls_get {neg : Bool} {rs : List (Nat × Nat)} {i j : Nat} (h : clsStep S neg rs i = some j) :
    ∃ c, slice S i j = [c] ∧ inRanges c rs ≠ neg := by
  have hj := cls_len h
  subst hj
  unfold clsStep at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hr; exact ⟨c, slice_one hc, by simpa using hr⟩
    · cases h
  · cases h

theorem lit_get {cps : List Nat} {i j : Nat} (h : litStep S cps false i = some j) : slice S i j = cps := by
  have hj := lit_len h
  subst hj
  unfold litStep at h; split at h
  · rename_i h'; exact litAt_slice h'
  · cases h

/-- `nx` is right (sec-tag-names). -/
theorem nx_sound (hX : ExtSound External.mayBeEmpty S X) : ∀ {e : Expr} {i : Nat} {Γ : Env}
    {j Γ' ts}, MatchT visible S X e i Γ (some (j, Γ', ts)) → nx e = true →
      ∃ c T, cL S i j ts = some c :: T ∧ c ≠ 47 := by
  have main : ∀ {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)},
      MatchT visible S X e i Γ r → ∀ {j Γ' ts}, r = some (j, Γ', ts) → nx e = true →
      ∃ c T, cL S i j ts = some c :: T ∧ c ≠ 47 := by
    intro e i Γ r h
    induction h with
    | @lit cps ci i Γ =>
      intro j Γ' ts hr hn
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨k, hk, h⟩ := hr; cases h
      cases ci
      · cases cps with
        | nil => simp [nx] at hn
        | cons c cs => rw [cL_nil, lit_get hk]; exact ⟨c, _, rfl, by simpa [nx] using hn⟩
      · simp [nx] at hn
    | cls =>
      intro j Γ' ts hr hn
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨k, hk, h⟩ := hr; cases h
      obtain ⟨c, h1, h2⟩ := cls_get hk
      rw [cL_nil, h1]
      refine ⟨c, _, rfl, ?_⟩
      rintro rfl
      exact h2 (by simpa [nx] using hn)
    | any | backref | ext => intro _ _ _ _ hn; simp [nx] at hn
    | @ref n b i Γ r hb hm ih =>
      intro j Γ' ts hr hn
      cases r with
      | none => cases hr
      | some p =>
        simp only [Option.map_some, Grammar.node, visible_hidden] at hr
        cases hr
        have hn : n = 22 := by simpa [nx] using hn
        subst hn
        have h22 := nx_rule
        rw [show grammar.rules[22]? = some b from hb] at h22
        show ∃ c T, cL S i p.1 [.node 22 i p.1 p.2.2] = _ ∧ _
        rw [cL_node, ite_eq_right (by decide)]
        exact ih rfl h22
    | @capture x e i Γ r _ ih =>
      intro j Γ' ts hr hn
      cases r with
      | none => cases hr
      | some p => cases hr; exact ih rfl hn
    | seqFail => intro _ _ _ hr; cases hr
    | @seqOk a c i Γ j₁ Γ₁ us r h1 h2 ih₁ ih₂ =>
      intro j Γ' ts hr hn
      cases r with
      | none => cases hr
      | some p =>
        cases hr
        rw [cL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl)]
        have key : (nx c = true ∧ j₁ = i ∧ us = []) ∨ nx a = true := by
          cases a with
          | not e => obtain ⟨rfl, -, rfl, -⟩ := not_inv h1; exact .inl ⟨hn, rfl, rfl⟩
          | and e => obtain ⟨rfl, -, rfl, -⟩ := and_inv h1; exact .inl ⟨hn, rfl, rfl⟩
          | _ => exact .inr hn
        rcases key with ⟨h, rfl, rfl⟩ | h
        · rw [cL_nil, slice_self]; exact ih₂ rfl h
        · obtain ⟨c, T, h3, h4⟩ := ih₁ rfl h
          exact ⟨c, T ++ _, by rw [h3]; rfl, h4⟩
    | choiceOk _ ih => intro j Γ' ts hr hn; simp only [nx, Bool.and_eq_true] at hn; exact ih hr hn.1
    | choiceNext _ _ _ ih₂ => intro j Γ' ts hr hn; simp only [nx, Bool.and_eq_true] at hn; exact ih₂ hr hn.2
    | @plus e _ _ _ _ ih =>
      intro j Γ' ts hr hn
      refine ih hr ?_
      cases e <;> first | exact hn | (simp [nx] at hn)
    | _ => intro _ _ _ _ hn; simp [nx] at hn
  intro e i Γ j Γ' ts h hn
  exact main h rfl hn

/-- `tl` is right (sec-closed-by-end-tag). -/
theorem tl_sound (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List (Option Nat)}, tl e b = true →
      (b = true → Tl u) → Tl (cL S i j ts ++ u) := by
  induction h with
  | @lit cps ci =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    cases ci
    · rw [cL_nil, lit_get hk]
      simp only [tl, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact Tl_chars (hu hb) _
      · exact Tl_gt _ (by simpa using hb)
    · simp [tl] at hb
  | cls | any | backref =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    rw [cL_nil]; exact Tl_chars (hu hb) _
  | ext =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    simp only [cL, items, itemT, PNode.start, PNode.stop, slice_self, List.map_nil, List.nil_append, cIs, cT,
      List.append_nil]
    exact Tl_chars (hu hb) _
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk a c i Γ j₁ Γ₁ us r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [cL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        List.append_assoc]
      simp only [tl] at hb
      split at hb
      · rename_i ha
        have ha : a = .ref 0 := by
                                                   unfold isRun0 at ha; split at ha
                                                   · rfl
                                                   · cases ha
        subst ha
        obtain ⟨b', Δ, cs, -, rfl, -, -⟩ := visible_ref h1
        rw [cL_node, ite_eq_left (by decide)]
        show (cL S j₁ p.1 p.2.2 ++ u).head? = some (some 62)
        unfold isGt at hb
        split at hb
        · obtain ⟨h3, h4, -, h5⟩ := lit_inv h2
          rw [h5, cL_nil, h4, litAt_slice h3]; rfl
        · obtain ⟨k, Δ', x, y, h3, h4, h5⟩ := seq_inv h2
          obtain ⟨h6, h7, -, h8⟩ := lit_inv h3
          rw [h5, cL_append (tiled_of_match visible_hidden hX h3 rfl) (tiled_of_match visible_hidden hX h4 rfl),
            h8, cL_nil, h7, litAt_slice h6]; rfl
        · cases hb
      · exact ih₁ rfl hb (fun h => ih₂ rfl h hu)
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [tl, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [tl, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
  | optOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [tl, Bool.and_eq_true] at hb; exact ih hr hb.2 hu
  | optNone =>
    intro _ _ _ hr b u hb hu; cases hr; simp only [tl, Bool.and_eq_true] at hb
    rw [cL_nil, slice_self]; exact hu hb.1
  | _ => intro _ _ _ _ _ _ hb; simp [tl] at hb

theorem Gd_first {c : Nat} (h : c ≠ 60) (T : List (Option Nat)) : Gd (some c :: T) := by
  refine ⟨by simp, ?_⟩
  intro r hr; cases hr; exact absurd rfl h

theorem Gd_lt {c : Nat} {T : List (Option Nat)} (h : c = 47 → Tl T) : Gd (some 60 :: some c :: T) := by
  refine ⟨by simp, ?_⟩
  intro r hr; cases hr
  refine ⟨by simp, ?_⟩
  intro r hr; cases hr; exact h rfl

/-- **`gd` is right** (sec-closed-by-end-tag). -/
theorem gd_sound (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List (Option Nat)}, gd e b = true →
      (b = true → Gd u) → Gd (cL S i j ts ++ u) := by
  induction h with
  | @lit cps ci =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    cases ci
    · rw [cL_nil, lit_get hk]
      simp only [gd] at hb
      split at hb
      · exact hu hb
      · cases hb
      · exact Gd_lt (fun h => by subst h; simp at hb)
      · rename_i h1 h2 h3
        cases cps with
        | nil => exact absurd rfl h1
        | cons c cs =>
          refine Gd_first ?_ _
          rintro rfl
          cases cs with
          | nil => exact h2 rfl
          | cons d ds => exact h3 _ _ rfl
    · simp [gd] at hb
  | cls =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    obtain ⟨c, h1, h2⟩ := cls_get hk
    rw [cL_nil, h1]
    refine Gd_first ?_ _
    rintro rfl
    exact h2 (by simpa [gd] using hb)
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr q u hq hu
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      show Gd (cL S i p.1 [.node n i p.1 p.2.2] ++ u)
      rw [cL_node]
      split
      · rename_i hn
        have ht := List.all_eq_true.mp good_table n (List.mem_range.mpr (lt_of_getElem? hb))
        have hg : (goodA ++ goodB).contains n = true := by
          simp only [gd, Bool.or_eq_true, Bool.and_eq_true] at hq
          simp only [List.contains_append, Bool.or_eq_true]
          exact hq.imp id (·.2)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
        rcases hn with rfl | rfl
        · rw [ht.1.2] at hg; cases hg
        · rw [ht.2] at hg; cases hg
      · exact ih rfl (good_rule hb hq) hu
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hb hu
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk a c i Γ j₁ Γ₁ us r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [cL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        List.append_assoc]
      simp only [gd] at hb
      split at hb
      · rename_i ha
        have ha : a = .lit [60] false := by
                                                   unfold isLt at ha; split at ha
                                                   · rfl
                                                   · cases ha
        subst ha
        obtain ⟨h3, h4, -, h5⟩ := lit_inv h1
        obtain ⟨c, T, h6, h7⟩ := nx_sound hX h2 hb
        rw [h6, h5, cL_nil, h4, litAt_slice h3]
        exact Gd_lt (fun h => absurd h h7)
      · split at hb
        · rename_i ha
          unfold isClose at ha; split at ha
          · obtain ⟨h3, h4, -, h5⟩ := lit_inv h1
            have h7 := tl_sound hX h2 (u := u) rfl hb (fun h => nomatch h)
            generalize cL S j₁ p.1 p.2.2 ++ u = v at h7 ⊢
            rw [h5, cL_nil, h4, litAt_slice h3]
            exact Gd_lt (fun _ => Tl_chars h7 _)
          · cases ha
        · exact ih₁ rfl hb (fun h => ih₂ rfl h hu)
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [gd, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [gd, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
  | optOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [gd, Bool.and_eq_true] at hb; exact ih hr hb.2 (fun _ => hu hb.1)
  | optNone | starDone =>
    intro _ _ _ hr b u hb hu; cases hr; simp only [gd, Bool.and_eq_true] at hb
    rw [cL_nil, slice_self]; exact hu hb.1
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      simp only [gd, Bool.and_eq_true] at hb
      rw [cL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        List.append_assoc]
      exact ih₁ rfl (b := true) hb.2 (fun _ => ih₂ rfl (b := true) (by simp [gd, hb.2]) (fun _ => hu hb.1))
  | @plus e _ _ _ _ ih =>
    intro j Γ' ts hr b u hb hu
    refine ih hr (b := b) ?_ hu
    simp only [gd] at hb ⊢
    split
    · rename_i h; unfold isLt at h; split at h
      · simp [gd] at hb
      · cases h
    · split
      · rename_i h; unfold isClose at h; split at h
        · simp [gd] at hb
        · cases h
      · exact hb
  | and h _ =>
    intro j Γ' ts hr b u hb hu
    obtain ⟨p, -, h⟩ := Option.map_eq_some_iff.mp hr
    cases h
    rw [cL_nil, slice_self]; exact hu hb
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr; rw [cL_nil, slice_self]; exact hu hb
    | some p => cases hr
  | _ => intro _ _ _ _ _ _ hb; simp [gd] at hb

/-- **`foll` is right** (sec-closed-by-end-tag): what follows a match of the nonterminal `l`. -/
theorem foll_sound (hX : ExtSound External.mayBeEmpty S X) {l : Nat} {e : Expr} {i : Nat}
    {Γ : Env} {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List (Option Nat)}, foll l e b = true →
      (b = true → Gd u) → ∀ {xs t ys}, ts = xs ++ t :: ys → t.label = .nt l →
        Gd (cL S t.stop j ys ++ u) := by
  have one : ∀ {a t : PNode} {xs ys : Forest}, [a] = xs ++ t :: ys → a = t ∧ ys = [] := by
    intro a t xs ys h
    cases xs with
    | nil => cases h; exact ⟨rfl, rfl⟩
    | cons x xs => cases xs <;> cases h
  have none' : ∀ {t : PNode} {xs ys : Forest}, [] = xs ++ t :: ys → False := by
    intro t xs ys h; cases xs <;> cases h
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h; exact (none' hs).elim
  | ext =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    obtain ⟨rfl, rfl⟩ := one hs
    cases hl
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr q u hq hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      obtain ⟨rfl, rfl⟩ := one hs
      cases hl
      show Gd (cL S p.1 p.1 [] ++ u)
      rw [cL_nil, slice_self]
      exact hu (by simpa [foll] using hq)
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hb hu
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      simp only [foll, Bool.and_eq_true] at hb
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rcases split_or hs with ⟨zs, rfl, rfl⟩ | ⟨zs, rfl, h3⟩
      · have := ih₁ rfl hb.2 (fun h => gd_sound hX h2 rfl h hu) rfl hl
        rwa [cL_append (tiled_split t1).2.2 t2, List.append_assoc]
      · exact ih₂ rfl hb.1 hu h3 hl
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [foll, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [foll, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ hr b u hb hu xs t ys hs hl; cases hr; exact (none' hs).elim
  | starDone => intro _ _ _ hr b u hb hu xs t ys hs hl; cases hr; exact (none' hs).elim
  | @starStep e _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rcases split_or hs with ⟨zs, rfl, rfl⟩ | ⟨zs, rfl, h3⟩
      · have := ih₁ rfl (b := b && gd e true) hb (fun h => gd_sound hX h2 rfl (b := b)
          (by simpa [gd] using h) hu) rfl hl
        rwa [cL_append (tiled_split t1).2.2 t2, List.append_assoc]
      · exact ih₂ rfl hb hu h3 hl
  | @plus e _ _ _ _ ih =>
    intro j Γ' ts hr b u hb hu
    refine ih hr (b := b) ?_ hu
    simp only [foll, Bool.and_eq_true] at hb ⊢
    refine ⟨hb, ?_⟩
    simpa [gd] using hb
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p => cases hr; exact (none' hs).elim
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    cases r with
    | none => cases hr; exact (none' hs).elim
    | some p => cases hr

/-! ## The text for the tokens -/

/-- An expression that matches white space only (sec-white-space-syntax). -/
def wsE : Expr → Bool
  | .cls neg rs => !neg && rs == wsRanges
  | .star e | .plus e => wsE e
  | .seq a b => wsE a && wsE b
  | _ => false

theorem isWs_ranges {c : Nat} (h : inRanges c wsRanges = true) : isWs c = true := by
  cases (inRanges_iff c).mp h with
  | enQuadToHairSpace h1 h2 => simp [isWs, h1, h2]
  | _ => decide

theorem ws_sound (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → wsE e = true → ∀ c ∈ slice S i j, isWs c = true := by
  induction h with
  | cls =>
    intro j Γ' ts hr hb c hc
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    obtain ⟨d, h1, h2⟩ := cls_get hk
    rw [h1] at hc
    simp only [wsE, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases List.mem_singleton.mp hc
    exact isWs_ranges (by simpa using h2)
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hb c hc
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      simp only [wsE, Bool.and_eq_true] at hb
      rw [slice_append S (tiled_of_match visible_hidden hX h1 rfl).le (tiled_of_match visible_hidden hX h2 rfl).le] at hc
      exact (List.mem_append.mp hc).elim (ih₁ rfl hb.1 c) (ih₂ rfl hb.2 c)
  | starDone => intro _ _ _ hr _ c hc; cases hr; rw [slice_self] at hc; cases hc
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hb c hc
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [slice_append S (tiled_of_match visible_hidden hX h1 rfl).le (tiled_of_match visible_hidden hX h2 rfl).le] at hc
      exact (List.mem_append.mp hc).elim (ih₁ rfl hb c) (ih₂ rfl hb c)
  | plus _ ih =>
    intro j Γ' ts hr hb
    exact ih hr (by simpa [wsE] using hb)
  | _ => intro _ _ _ _ hb; simp [wsE] at hb

/-- The text of a run is white space (sec-white-space-syntax). -/
theorem run_ws (hX : ExtSound External.mayBeEmpty S X) {n i j : Nat} {cs : Forest} (h : DerT S X (.node n i j cs))
    (hn : n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) : ∀ c ∈ slice S i j, isWs c = true := by
  obtain ⟨⟨-, -, b, Γ, Δ, hb, hm⟩, -⟩ := h
  refine ws_sound hX hm rfl ?_
  have h0 : (grammar.rules[NT.OptionalWhiteSpace]?).all wsE = true := by decide +kernel
  have h1 : (grammar.rules[NT.RequiredWhiteSpace]?).all wsE = true := by decide +kernel
  have hb : grammar.rules[n]? = some b := hb
  rcases hn with rfl | rfl
  · rw [hb] at h0; exact h0
  · rw [hb] at h1; exact h1

mutual
/-- The text of a tree is one for its tokens (notation.ws.optional). -/
theorem real_T (hX : ExtSound External.mayBeEmpty S X) : ∀ {t : PNode}, DerT S X t → ∀ {l B}, Real l B →
    Real (slice S t.start t.stop ++ l) (cT (itemT S t) ++ B)
  | .node n i j cs, h, l, B, hB => by
    simp only [itemT, PNode.start, PNode.stop]
    split
    · rename_i hn; exact ⟨_, _, rfl, run_ws hX h hn, hB⟩
    · exact real_L hX h.2 (der_tiled hX h) h.1.2.1 hB
  | .ext x i j, h, l, B, hB => by
    simp only [itemT, cT, PNode.start, PNode.stop]
    exact Real_chars hB _
/-- `real_T` for a forest. -/
theorem real_L (hX : ExtSound External.mayBeEmpty S X) : ∀ {ts : Forest} {i j : Nat}, DerL S X ts →
    Tiled i ts j → j ≤ S.size → ∀ {l B}, Real l B → Real (slice S i j ++ l) (cL S i j ts ++ B)
  | [], i, j, _, _, _, l, B, hB => by rw [cL_nil]; exact Real_chars hB _
  | t :: ts, i, j, h, h', hj, l, B, hB => by
    have h2 := h'.2.2.le
    have h3 := h'.1
    have h4 := h'.2.1
    have e : slice S i j = slice S i t.start ++ (slice S t.start t.stop ++ slice S t.stop j) := by
      rw [← slice_append S h4 h2, ← slice_append S h3 (Nat.le_trans h4 h2)]
    rw [e]
    simp only [cL, items, cIs_append, cIs_chars, cIs, List.append_assoc]
    exact Real_chars (real_T hX h.1 (real_L hX h.2 h'.2.2 hj hB)) _
end

end

end SvelteSyntax.Pkg00Front16
