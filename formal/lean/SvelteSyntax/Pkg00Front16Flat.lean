/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **a parse tree as a sequence of code points and
  runs of white space** (notation.tests.whitespace-insignificant, notation.ws.optional). `flatT` gives
  for a parse tree with the nodes of `_` and `__` one token for each code point outside of them, and one
  token with its length for each match of `_` or `__`. Two source texts with the same skeleton have
  token sequences that differ only in these lengths. `lc`, `fc`, `bef` and `aft` compute from the
  grammar at which ends of a construct there is a code point and not a run.
-/
import SvelteSyntax.Pkg00Front03Nodes

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-- A token (sec-white-space-syntax): a code point, or a match of `_` or `__` with its length. -/
abbrev Tk := Option Nat

/-- The number of code points of a token sequence (sec-white-space-syntax). -/
def len : List Tk → Nat
  | [] => 0
  | none :: w => 1 + len w
  | some n :: w => n + len w

/-- The tokens without the lengths of the runs (sec-white-space-syntax). -/
def sh (w : List Tk) : List Bool := w.map Option.isNone

/-- `k` code points (sec-white-space-syntax). -/
abbrev ch (k : Nat) : List Tk := List.replicate k none

theorem len_append (a b : List Tk) : len (a ++ b) = len a + len b := by
  induction a with
  | nil => simp [len]
  | cons x a ih => cases x <;> simp [len, ih, Nat.add_assoc]

theorem len_ch (k : Nat) : len (ch k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ch, List.replicate_succ, len] at ih ⊢; omega

theorem sh_append (a b : List Tk) : sh (a ++ b) = sh a ++ sh b := List.map_append

mutual
/-- The tokens of a tree (sec-white-space-syntax). -/
def flatT : PNode → List Tk
  | .node n i j cs => if n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace then [some (j - i)]
      else flatL i j cs
  | .ext _ i j => ch (j - i)
/-- The tokens of the range from `i` to `j` with the trees `ts` (sec-white-space-syntax). -/
def flatL (i j : Nat) : Forest → List Tk
  | [] => ch (j - i)
  | t :: ts => ch (t.start - i) ++ (flatT t ++ flatL t.stop j ts)
end

theorem ch_add (a b : Nat) : ch a ++ ch b = ch (a + b) := List.replicate_append_replicate

/-- The tokens of two adjacent ranges (sec-white-space-syntax). -/
theorem flatL_append : ∀ {xs ys : Forest} {i k j : Nat}, Tiled i xs k → Tiled k ys j →
    flatL i j (xs ++ ys) = flatL i k xs ++ flatL k j ys
  | [], [], i, k, j, h, h' => by
    simp only [Tiled, List.nil_append, flatL, ch_add] at *; congr 1; omega
  | [], y :: ys, i, k, j, h, h' => by
    simp only [Tiled, List.nil_append, flatL] at *
    rw [← List.append_assoc (ch (k - i)), ch_add]; congr 2; omega
  | x :: xs, ys, i, k, j, h, h' => by
    simp only [List.cons_append, flatL, flatL_append h.2.2 h', List.append_assoc]

theorem tiled_split : ∀ {xs ys : Forest} {t : PNode} {i j : Nat}, Tiled i (xs ++ t :: ys) j →
    Tiled i xs t.start ∧ t.start ≤ t.stop ∧ Tiled t.stop ys j
  | [], _, _, _, _, h => ⟨h.1, h.2.1, h.2.2⟩
  | x :: xs, _, _, _, _, h => by
    have := tiled_split h.2.2
    exact ⟨⟨h.1, h.2.1, this.1⟩, this.2⟩

/-- The tokens before, in and after a tree of a forest (sec-white-space-syntax). -/
theorem flatL_split {xs ys : Forest} {t : PNode} {i j : Nat} (h : Tiled i (xs ++ t :: ys) j) :
    flatL i j (xs ++ t :: ys) = flatL i t.start xs ++ (flatT t ++ flatL t.stop j ys) := by
  obtain ⟨h1, h2, h3⟩ := tiled_split h
  rw [flatL_append h1 (show Tiled t.start (t :: ys) j from ⟨Nat.le_refl _, h2, h3⟩)]
  simp [flatL]

section
variable {S : Array Nat} {X : Ext}

/-- The children of a tree of a match tile its range (sec-grammar-notation-goal). -/
theorem der_tiled (hX : ExtSound External.mayBeEmpty S X) {n i j : Nat} {cs : Forest}
    (h : DerT S X (.node n i j cs)) : Tiled i cs j := by
  obtain ⟨⟨-, -, b, Γ, Δ, -, hm⟩, -⟩ := h
  exact tiled_of_match visible_hidden hX hm rfl

theorem der_le (hX : ExtSound External.mayBeEmpty S X) {t : PNode} (h : DerT S X t) :
    t.start ≤ t.stop ∧ t.stop ≤ S.size := by
  cases t with
  | node n i j cs => exact ⟨h.1.1, h.1.2.1⟩
  | ext x i j => have := hX _ _ _ h; exact ⟨this.1, this.2.1⟩

mutual
/-- The tokens of a tree are as long as its range (sec-white-space-syntax). -/
theorem len_flatT (hX : ExtSound External.mayBeEmpty S X) : ∀ {t : PNode}, DerT S X t →
    len (flatT t) = t.stop - t.start
  | .node n i j cs, h => by
    simp only [flatT]
    split
    · simp [len, PNode.start, PNode.stop]
    · exact len_flatL hX h.2 (der_tiled hX h)
  | .ext x i j, h => len_ch _
/-- `len_flatT` for a forest. -/
theorem len_flatL (hX : ExtSound External.mayBeEmpty S X) : ∀ {ts : Forest} {i j : Nat},
    DerL S X ts → Tiled i ts j → len (flatL i j ts) = j - i
  | [], i, j, _, _ => len_ch _
  | t :: ts, i, j, h, h' => by
    have h2 := h'.2.2.le
    have h3 := h'.1
    have h4 := h'.2.1
    simp only [flatL, len_append, len_ch, len_flatT hX h.1, len_flatL hX h.2 h'.2.2]
    omega
end

mutual
/-- The tokens of an item, without lengths (sec-white-space-syntax). -/
def shI : Item → List Bool
  | .char _ => [true]
  | .ws => [false]
  | .ext _ l => List.replicate l.length true
  | .node _ is => shIs is
/-- `shI` for a list of items. -/
def shIs : List Item → List Bool
  | [] => []
  | i :: is => shI i ++ shIs is
end

theorem shIs_append : ∀ a b : List Item, shIs (a ++ b) = shIs a ++ shIs b
  | [], _ => rfl
  | x :: a, b => by simp only [List.cons_append, shIs, shIs_append a b, List.append_assoc]

theorem shIs_chars : ∀ l : List Nat, shIs (l.map .char) = List.replicate l.length true
  | [] => rfl
  | _ :: l => by
    simp only [List.map_cons, shIs, shI, shIs_chars l, List.length_cons, List.replicate_succ]; rfl

theorem sh_ch (k : Nat) : sh (ch k) = List.replicate k true := by simp [sh, ch]

mutual
/-- The shape of the tokens of a tree is in its item (notation.ws.optional). -/
theorem sh_flatT (hX : ExtSound External.mayBeEmpty S X) : ∀ {t : PNode}, DerT S X t →
    sh (flatT t) = shI (itemT S t)
  | .node n i j cs, h => by
    simp only [flatT, itemT]
    split
    · rfl
    · exact sh_flatL hX h.2 (der_tiled hX h) h.1.2.1
  | .ext x i j, h => by
    have := hX _ _ _ h
    simp only [flatT, itemT, shI, sh_ch, slice_length S this.2.1]
/-- `sh_flatT` for a forest. -/
theorem sh_flatL (hX : ExtSound External.mayBeEmpty S X) : ∀ {ts : Forest} {i j : Nat},
    DerL S X ts → Tiled i ts j → j ≤ S.size → sh (flatL i j ts) = shIs (items S i j ts)
  | [], i, j, _, _, h => by
    simp only [flatL, items, sh_ch, shIs_chars, slice_length S h]
  | t :: ts, i, j, h, h', hj => by
    have := der_le hX h.1
    simp only [flatL, items, sh_append, sh_ch, shIs_append, shIs_chars, shIs,
      slice_length S (show t.start ≤ S.size by omega), sh_flatT hX h.1, sh_flatL hX h.2 h'.2.2 hj]
end
end

/-! ## Ends of constructs -/

/-- The last token is a code point (sec-white-space-syntax). -/
def Last (u : List Tk) : Prop := u.getLast? = some none
/-- The first token is a code point (sec-white-space-syntax). -/
def First (u : List Tk) : Prop := u.head? = some none

theorem last_ch {u : List Tk} {k : Nat} (h : 0 < k ∨ Last u) : Last (u ++ ch k) := by
  cases k with
  | zero => simpa [ch] using h
  | succ k => simp [Last, ch, List.replicate_succ', ← List.append_assoc]

theorem first_ch {u : List Tk} {k : Nat} (h : 0 < k ∨ First u) : First (ch k ++ u) := by
  cases k with
  | zero => simpa [ch] using h
  | succ k => simp [First, ch, List.replicate_succ]

/-- Nonterminals whose match has a last token, a code point (sec-white-space-syntax). -/
def lastA : List Nat :=
  [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 30, 33, 44, 57,
   59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82,
   83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 99, 100, 102, 104, 105, 107, 110, 111,
   114, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136,
   137, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 155, 157, 158, 159, 160, 161,
   162, 164, 165, 166, 167, 168, 169, 170, 172, 178, 179]
/-- Nonterminals whose match has no token or a code point as its last token. -/
def lastB : List Nat :=
  [6, 15, 31, 32, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 98, 101, 103, 106, 108, 109, 112,
   113, 115, 116, 140, 141, 142, 163, 171]
/-- Nonterminals whose match has a first token, a code point (sec-white-space-syntax). -/
def firstA : List Nat :=
  [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29,
   30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65,
   66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92,
   93, 94, 95, 96, 97, 99, 100, 102, 104, 105, 107, 110, 111, 114, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 143, 144, 145, 146, 147,
   148, 149, 150, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 166, 167,
   168, 169, 170, 172, 173, 175, 176, 178, 179, 180, 181]
/-- Nonterminals whose match has no token or a code point as its first token. -/
def firstB : List Nat :=
  [6, 15, 31, 32, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 98, 103, 108, 112, 115, 140, 141,
   142, 163, 171]

/-- Whether the text up to the end of a match of the expression ends with a code point, when `b` says
    that the text before the match does (sec-white-space-syntax). -/
def lc : Expr → Bool → Bool
  | .lit cps _, b => b || !cps.isEmpty
  | .cls _ _, _ | .any, _ => true
  | .ext x, b => b || !External.mayBeEmpty x
  | .ref n, b => lastA.contains n || (b && lastB.contains n)
  | .capture _ e, b => lc e b
  | .seq a c, b => lc c (lc a b)
  | .choice a c, b => lc a b && lc c b
  | .opt e, b => b && lc e b
  | .star e, b => b && lc e true
  | .plus e, b => lc e b && lc e true
  | .backref _, b | .and _, b | .not _, b => b

/-- `lc` from the right: whether the text from the start of a match begins with a code point. -/
def fc : Expr → Bool → Bool
  | .lit cps _, b => b || !cps.isEmpty
  | .cls _ _, _ | .any, _ => true
  | .ext x, b => b || !External.mayBeEmpty x
  | .ref n, b => firstA.contains n || (b && firstB.contains n)
  | .capture _ e, b => fc e b
  | .seq a c, b => fc a (fc c b)
  | .choice a c, b => fc a b && fc c b
  | .opt e, b => b && fc e b
  | .star e, b => b && fc e true
  | .plus e, b => fc e (b && fc e true)
  | .backref _, b | .and _, b | .not _, b => b

/-- Whether `q` holds, before each match with the label `l` in a match of the expression, for the
    knowledge that the text before it ends with a code point (sec-white-space-syntax). -/
def bef (l : Label) (q : Bool → Bool) : Expr → Bool → Bool
  | .ref n, b => !(l == .nt n) || q b
  | .ext x, b => !(l == .ext x) || q b
  | .capture _ e, b | .opt e, b => bef l q e b
  | .seq a c, b => bef l q a b && bef l q c (lc a b)
  | .choice a c, b => bef l q a b && bef l q c b
  | .star e, b => bef l q e (b && lc e true)
  | .plus e, b => bef l q e b && bef l q e (lc e b && lc e true)
  | _, _ => true

/-- `bef` from the right: the text after each match with the label `l`. -/
def aft (l : Label) (q : Bool → Bool) : Expr → Bool → Bool
  | .ref n, b => !(l == .nt n) || q b
  | .ext x, b => !(l == .ext x) || q b
  | .capture _ e, b | .opt e, b => aft l q e b
  | .seq a c, b => aft l q c b && aft l q a (fc c b)
  | .choice a c, b => aft l q a b && aft l q c b
  | .star e, b => aft l q e (b && fc e true)
  | .plus e, b => aft l q e (b && fc e true)
  | _, _ => true

theorem last_table : (List.range grammar.rules.size).all (fun n =>
    (!lastA.contains n || (lc ((grammar.rules[n]?).getD .any) false &&
      n != NT.OptionalWhiteSpace && n != NT.RequiredWhiteSpace)) &&
    (!lastB.contains n || (lc ((grammar.rules[n]?).getD .any) true &&
      n != NT.OptionalWhiteSpace && n != NT.RequiredWhiteSpace))) = true := by decide +kernel

theorem first_table : (List.range grammar.rules.size).all (fun n =>
    (!firstA.contains n || (fc ((grammar.rules[n]?).getD .any) false &&
      n != NT.OptionalWhiteSpace && n != NT.RequiredWhiteSpace)) &&
    (!firstB.contains n || (fc ((grammar.rules[n]?).getD .any) true &&
      n != NT.OptionalWhiteSpace && n != NT.RequiredWhiteSpace))) = true := by decide +kernel

/-- The tables for one production (sec-white-space-syntax). -/
theorem last_rule {n : Nat} {b : Expr} (hb : visible.rules[n]? = some b) {q : Bool}
    (h : lc (.ref n) q = true) : lc b q = true ∧ ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) := by
  have hb : grammar.rules[n]? = some b := hb
  have := List.all_eq_true.mp last_table n (List.mem_range.mpr (lt_of_getElem? hb))
  rw [hb] at this
  simp only [lc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.getD_some, bne_iff_ne] at h this
  have mono : ∀ (e : Expr), lc e false = true → lc e true = true := by
    intro e
    have : ∀ (e : Expr) (a b : Bool), (a = true → b = true) → lc e a = true → lc e b = true := by
      intro e
      induction e with
      | seq a c iha ihc => exact fun x y h h' => ihc _ _ (iha _ _ h) h'
      | choice a c iha ihc =>
        intro x y h; simp only [lc, Bool.and_eq_true]; exact fun h' => ⟨iha _ _ h h'.1, ihc _ _ h h'.2⟩
      | capture _ e ih => exact ih
      | opt e ih | star e ih | plus e ih =>
        intro x y h; simp only [lc, Bool.and_eq_true]
        first
          | exact fun h' => ⟨h h'.1, ih _ _ h h'.2⟩
          | exact fun h' => ⟨h h'.1, h'.2⟩
          | exact fun h' => ⟨ih _ _ h h'.1, h'.2⟩
      | lit cps _ => intro x y h; simp only [lc, Bool.or_eq_true]; exact fun h' => h'.imp h id
      | ext _ => intro x y h; simp only [lc, Bool.or_eq_true]; exact fun h' => h'.imp h id
      | ref _ => intro x y h; simp only [lc, Bool.or_eq_true, Bool.and_eq_true]; exact fun h' => h'.imp id (fun h' => ⟨h h'.1, h'.2⟩)
      | cls | any => intro x y h h'; rfl
      | backref | and | not => exact fun x y h => h
    exact this e _ _ (by simp)
  rcases h with h | ⟨rfl, h⟩
  · have := this.1.resolve_left (by rw [h]; decide)
    refine ⟨?_, by simp [this.1.2, this.2]⟩
    cases q
    · exact this.1.1
    · exact mono _ this.1.1
  · have := this.2.resolve_left (by rw [h]; decide)
    exact ⟨this.1.1, by simp [this.1.2, this.2]⟩

/-- The tables for one production (sec-white-space-syntax). -/
theorem first_rule {n : Nat} {b : Expr} (hb : visible.rules[n]? = some b) {q : Bool}
    (h : fc (.ref n) q = true) : fc b q = true ∧ ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) := by
  have hb : grammar.rules[n]? = some b := hb
  have := List.all_eq_true.mp first_table n (List.mem_range.mpr (lt_of_getElem? hb))
  rw [hb] at this
  simp only [fc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.getD_some, bne_iff_ne] at h this
  have mono : ∀ (e : Expr) (a b : Bool), (a = true → b = true) → fc e a = true → fc e b = true := by
    intro e
    induction e with
    | seq a c iha ihc => exact fun x y h h' => iha _ _ (ihc _ _ h) h'
    | choice a c iha ihc =>
      intro x y h; simp only [fc, Bool.and_eq_true]; exact fun h' => ⟨iha _ _ h h'.1, ihc _ _ h h'.2⟩
    | capture _ e ih => exact ih
    | opt e ih => intro x y h; simp only [fc, Bool.and_eq_true]; exact fun h' => ⟨h h'.1, ih _ _ h h'.2⟩
    | star e ih => intro x y h; simp only [fc, Bool.and_eq_true]; exact fun h' => ⟨h h'.1, h'.2⟩
    | plus e ih =>
      intro x y h; simp only [fc]
      exact ih _ _ (by simp only [Bool.and_eq_true]; exact fun h' => ⟨h h'.1, h'.2⟩)
    | lit cps _ => intro x y h; simp only [fc, Bool.or_eq_true]; exact fun h' => h'.imp h id
    | ext _ => intro x y h; simp only [fc, Bool.or_eq_true]; exact fun h' => h'.imp h id
    | ref _ => intro x y h; simp only [fc, Bool.or_eq_true, Bool.and_eq_true]; exact fun h' => h'.imp id (fun h' => ⟨h h'.1, h'.2⟩)
    | cls | any => intro x y h h'; rfl
    | backref | and | not => exact fun x y h => h
  rcases h with h | ⟨rfl, h⟩
  · have := this.1.resolve_left (by rw [h]; decide)
    exact ⟨mono _ _ _ (by simp) this.1.1, by simp [this.1.2, this.2]⟩
  · have := this.2.resolve_left (by rw [h]; decide)
    exact ⟨this.1.1, by simp [this.1.2, this.2]⟩

section
variable {S : Array Nat} {X : Ext}

theorem lit_len {cps : List Nat} {ci : Bool} {i j : Nat} (h : litStep S cps ci i = some j) :
    j = i + cps.length := by
  unfold litStep at h; split at h <;> simp_all

theorem cls_len {neg : Bool} {rs : List (Nat × Nat)} {i j : Nat} (h : clsStep S neg rs i = some j) :
    j = i + 1 := by
  unfold clsStep at h; split at h
  · split at h <;> simp_all
  · cases h

theorem any_len {i j : Nat} (h : anyStep S i = some j) : j = i + 1 := by
  unfold anyStep at h; split at h <;> simp_all

theorem ext_lt (hX : ExtSound External.mayBeEmpty S X) {x : External} {i j : Nat} (h : X x i = some j) :
    i ≤ j ∧ (External.mayBeEmpty x = false → i < j) := by
  have := hX _ _ _ h
  refine ⟨this.1, fun h' => ?_⟩
  have h2 : j ≠ i := fun h3 => by have := this.2.2 h3; rw [h'] at this; cases this
  omega

/-- **The end of a construct** (sec-white-space-syntax): `lc` is right. -/
theorem lc_sound (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List Tk}, lc e b = true →
      (b = true → Last u) → Last (u ++ flatL i j ts) := by
  induction h with
  | lit =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    rw [lit_len hk]
    simp only [flatL, lc, Bool.or_eq_true] at hb ⊢
    refine last_ch (hb.symm.imp (fun h => ?_) hu)
    rename_i cps _ _ _
    cases cps with
    | nil => simp at h
    | cons => simp
  | cls =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    have := cls_len hk
    exact last_ch (.inl (by omega))
  | any =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    have := any_len hk
    exact last_ch (.inl (by omega))
  | backref =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    exact last_ch (.inr (hu hb))
  | ext =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    have := ext_lt hX hk
    simp only [flatL, flatT, PNode.start, PNode.stop, Nat.sub_self, ch, List.replicate_zero, List.nil_append,
      List.append_nil]
    simp only [lc, Bool.or_eq_true, Bool.not_eq_true'] at hb
    exact last_ch (hb.symm.imp (fun h => by have := this.2 h; omega) hu)
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr q u hq hu
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      obtain ⟨h1, h2⟩ := last_rule hb hq
      have := ih rfl h1 hu
      show Last (u ++ flatL i p.1 [.node n i p.1 p.2.2])
      simp only [flatL, flatT, ite_eq_right h2, PNode.start, PNode.stop, Nat.sub_self, ch, List.replicate_zero,
        List.nil_append, List.append_nil]
      exact this
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hb hu
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [flatL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        ← List.append_assoc]
      exact ih₂ rfl hb (fun h => ih₁ rfl h hu)
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [lc, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [lc, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
  | optOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [lc, Bool.and_eq_true] at hb; exact ih hr hb.2 hu
  | optNone =>
    intro _ _ _ hr b u hb hu; cases hr; simp only [lc, Bool.and_eq_true] at hb
    exact last_ch (.inr (hu hb.1))
  | starDone =>
    intro _ _ _ hr b u hb hu; cases hr; simp only [lc, Bool.and_eq_true] at hb
    exact last_ch (.inr (hu hb.1))
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      simp only [lc, Bool.and_eq_true] at hb
      rw [flatL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        ← List.append_assoc]
      exact ih₂ rfl (b := true) (by simp [lc, hb.2]) (fun _ => ih₁ rfl (b := true) hb.2 (fun _ => hu hb.1))
  | plus _ ih =>
    intro j Γ' ts hr b u hb hu
    exact ih hr (by simpa only [lc] using hb) hu
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p => cases hr; exact last_ch (.inr (hu hb))
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr; exact last_ch (.inr (hu hb))
    | some p => cases hr

/-- **The start of a construct** (sec-white-space-syntax): `fc` is right. -/
theorem fc_sound (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List Tk}, fc e b = true →
      (b = true → First u) → First (flatL i j ts ++ u) := by
  induction h with
  | lit =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    rw [lit_len hk]
    simp only [flatL, fc, Bool.or_eq_true] at hb ⊢
    refine first_ch (hb.symm.imp (fun h => ?_) hu)
    rename_i cps _ _ _
    cases cps with
    | nil => simp at h
    | cons => simp
  | cls =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    have := cls_len hk
    exact first_ch (.inl (by omega))
  | any =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    have := any_len hk
    exact first_ch (.inl (by omega))
  | backref =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    exact first_ch (.inr (hu hb))
  | ext =>
    intro j Γ' ts hr b u hb hu
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    have := ext_lt hX hk
    simp only [flatL, flatT, PNode.start, PNode.stop, Nat.sub_self, ch, List.replicate_zero, List.nil_append,
      List.append_nil]
    simp only [fc, Bool.or_eq_true, Bool.not_eq_true'] at hb
    exact first_ch (hb.symm.imp (fun h => by have := this.2 h; omega) hu)
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr q u hq hu
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      obtain ⟨h1, h2⟩ := first_rule hb hq
      have := ih rfl h1 hu
      show First (flatL i p.1 [.node n i p.1 p.2.2] ++ u)
      simp only [flatL, flatT, ite_eq_right h2, PNode.start, PNode.stop, Nat.sub_self, ch, List.replicate_zero,
        List.nil_append, List.append_nil]
      exact this
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hb hu
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rw [flatL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        List.append_assoc]
      exact ih₁ rfl hb (fun h => ih₂ rfl h hu)
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [fc, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [fc, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
  | optOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [fc, Bool.and_eq_true] at hb; exact ih hr hb.2 hu
  | optNone =>
    intro _ _ _ hr b u hb hu; cases hr; simp only [fc, Bool.and_eq_true] at hb
    exact first_ch (.inr (hu hb.1))
  | starDone =>
    intro _ _ _ hr b u hb hu; cases hr; simp only [fc, Bool.and_eq_true] at hb
    exact first_ch (.inr (hu hb.1))
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      simp only [fc, Bool.and_eq_true] at hb
      rw [flatL_append (tiled_of_match visible_hidden hX h1 rfl) (tiled_of_match visible_hidden hX h2 rfl),
        List.append_assoc]
      exact ih₁ rfl (b := true) hb.2 (fun _ => ih₂ rfl (b := true) (by simp [fc, hb.2]) (fun _ => hu hb.1))
  | plus _ ih =>
    intro j Γ' ts hr b u hb hu
    exact ih hr (by simpa only [fc] using hb) hu
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr
    | some p => cases hr; exact first_ch (.inr (hu hb))
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr b u hb hu
    cases r with
    | none => cases hr; exact first_ch (.inr (hu hb))
    | some p => cases hr

/-- A tree in one of two forests (sec-grammar-notation-goal). -/
theorem split_or {xs ys as bs : Forest} {t : PNode} (h : as ++ bs = xs ++ t :: ys) :
    (∃ zs, as = xs ++ t :: zs ∧ ys = zs ++ bs) ∨ (∃ zs, xs = as ++ zs ∧ bs = zs ++ t :: ys) := by
  rcases List.append_eq_append_iff.mp h with ⟨zs, h1, h2⟩ | ⟨zs, h1, h2⟩
  · exact .inr ⟨zs, h1, h2⟩
  · cases zs with
    | nil => exact .inr ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons z zs => cases h2; exact .inl ⟨zs, h1, rfl⟩

/-- `bef` is right (sec-white-space-syntax). -/
theorem bef_sound (hX : ExtSound External.mayBeEmpty S X) {l : Label} {q : Bool → Bool} {e : Expr} {i : Nat}
    {Γ : Env} {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List Tk}, bef l q e b = true →
      (b = true → Last u) → ∀ {xs t ys}, ts = xs ++ t :: ys → t.label = l →
        ∃ b', q b' = true ∧ (b' = true → Last (u ++ flatL i t.start xs)) := by
  have one : ∀ {a t : PNode} {xs ys : Forest}, [a] = xs ++ t :: ys → a = t ∧ xs = [] := by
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
    subst hl
    refine ⟨b, by simpa [bef, PNode.label] using hb, fun h => last_ch (.inr (hu h))⟩
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr q u hq hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      obtain ⟨rfl, rfl⟩ := one hs
      subst hl
      refine ⟨_, by simpa [bef, PNode.label] using hq, fun h => last_ch (.inr (hu h))⟩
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
      simp only [bef, Bool.and_eq_true] at hb
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rcases split_or hs with ⟨zs, rfl, -⟩ | ⟨zs, rfl, h3⟩
      · exact ih₁ rfl hb.1 hu rfl hl
      · obtain ⟨b', h4, h5⟩ := ih₂ rfl hb.2 (fun h => lc_sound hX h1 rfl h hu) h3 hl
        refine ⟨b', h4, fun h => ?_⟩
        have t3 : Tiled _ (zs ++ t :: ys) _ := h3 ▸ t2
        rw [flatL_append t1 (tiled_split t3).1, ← List.append_assoc]; exact h5 h
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [bef, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [bef, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ hr b u hb hu xs t ys hs hl; cases hr; exact (none' hs).elim
  | starDone => intro _ _ _ hr b u hb hu xs t ys hs hl; cases hr; exact (none' hs).elim
  | @starStep e _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr b u hb hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      simp only [bef] at hb
      have hu' : (b && lc e true) = true → Last u := fun h => by
        rw [Bool.and_eq_true] at h; exact hu h.1
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rcases split_or hs with ⟨zs, rfl, -⟩ | ⟨zs, rfl, h3⟩
      · exact ih₁ rfl hb hu' rfl hl
      · obtain ⟨b', h4, h5⟩ := ih₂ rfl (b := b && lc e true)
          (u := u ++ flatL _ _ _) (by simpa [bef, Bool.and_assoc] using hb)
          (fun h => lc_sound hX h1 rfl (b := b && lc e true) (by
            rw [h]; rw [Bool.and_eq_true] at h; exact h.2) hu') h3 hl
        refine ⟨b', h4, fun h => ?_⟩
        have t3 : Tiled _ (zs ++ t :: ys) _ := h3 ▸ t2
        rw [flatL_append t1 (tiled_split t3).1, ← List.append_assoc]; exact h5 h
  | plus _ ih =>
    intro j Γ' ts hr b u hb hu
    exact ih hr (by simpa only [bef] using hb) hu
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

/-- `aft` is right (sec-white-space-syntax). -/
theorem aft_sound (hX : ExtSound External.mayBeEmpty S X) {l : Label} {q : Bool → Bool} {e : Expr} {i : Nat}
    {Γ : Env} {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∀ {b : Bool} {u : List Tk}, aft l q e b = true →
      (b = true → First u) → ∀ {xs t ys}, ts = xs ++ t :: ys → t.label = l →
        ∃ b', q b' = true ∧ (b' = true → First (flatL t.stop j ys ++ u)) := by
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
    subst hl
    refine ⟨b, by simpa [aft, PNode.label] using hb, fun h => first_ch (.inr (hu h))⟩
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr q u hq hu xs t ys hs hl
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      obtain ⟨rfl, rfl⟩ := one hs
      subst hl
      refine ⟨_, by simpa [aft, PNode.label] using hq, fun h => first_ch (.inr (hu h))⟩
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
      simp only [aft, Bool.and_eq_true] at hb
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rcases split_or hs with ⟨zs, rfl, rfl⟩ | ⟨zs, rfl, h3⟩
      · obtain ⟨b', h4, h5⟩ := ih₁ rfl hb.2 (fun h => fc_sound hX h2 rfl h hu) rfl hl
        refine ⟨b', h4, fun h => ?_⟩
        rw [flatL_append (tiled_split t1).2.2 t2, List.append_assoc]; exact h5 h
      · exact ih₂ rfl hb.1 hu h3 hl
  | choiceOk _ ih =>
    intro j Γ' ts hr b u hb hu; simp only [aft, Bool.and_eq_true] at hb; exact ih hr hb.1 hu
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr b u hb hu; simp only [aft, Bool.and_eq_true] at hb; exact ih₂ hr hb.2 hu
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
      · obtain ⟨b', h4, h5⟩ := ih₁ rfl (b := b && fc e true) hb (fun h => fc_sound hX h2 rfl (b := b)
          (by simpa [fc] using h) hu) rfl hl
        refine ⟨b', h4, fun h => ?_⟩
        rw [flatL_append (tiled_split t1).2.2 t2, List.append_assoc]; exact h5 h
      · exact ih₂ rfl hb hu h3 hl
  | plus _ ih =>
    intro j Γ' ts hr b u hb hu
    exact ih hr (by simp only [aft, Bool.and_eq_true] at hb ⊢; exact ⟨hb, by simpa [fc] using hb⟩) hu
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

end

end SvelteSyntax.Pkg00Front16
