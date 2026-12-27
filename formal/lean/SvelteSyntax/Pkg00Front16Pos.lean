/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **corresponding positions of two source texts
  with the same skeleton** (notation.tests.whitespace-insignificant). `SAt F₁ F₂ p₁ p₂`: the
  positions `p₁` and `p₂` are before the same code point outside of the runs of white space; `EAt`:
  after the same one. `K p` relates the children of corresponding nodes of the nonterminal `p`, with
  the places of both in the token sequences of the texts.
-/
import SvelteSyntax.Pkg00Front16Rest

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03

/-! ## Positions -/

/-- The positions before the same code point (sec-white-space-syntax). -/
def SAt (F₁ F₂ : List Tk) (p₁ p₂ : Nat) : Prop :=
  ∃ a₁ a₂ z₁ z₂, F₁ = a₁ ++ z₁ ∧ F₂ = a₂ ++ z₂ ∧ sh a₁ = sh a₂ ∧ len a₁ = p₁ ∧ len a₂ = p₂ ∧
    First z₁ ∧ First z₂

/-- The positions after the same code point (sec-white-space-syntax). -/
def EAt (F₁ F₂ : List Tk) (p₁ p₂ : Nat) : Prop :=
  ∃ a₁ a₂ z₁ z₂, F₁ = a₁ ++ z₁ ∧ F₂ = a₂ ++ z₂ ∧ sh a₁ = sh a₂ ∧ len a₁ = p₁ ∧ len a₂ = p₂ ∧
    Last a₁ ∧ Last a₂

theorem Last.of_sh {a b : List Tk} (h : sh a = sh b) (ha : Last a) : Last b := by
  have e : ∀ u : List Tk, Last u ↔ (sh u).getLast? = some true := by
    intro u; simp only [Last, sh, List.getLast?_map]
    cases u.getLast? with
    | none => simp
    | some x => cases x <;> simp
  rw [e, ← h, ← e]; exact ha

theorem First.of_sh {a b : List Tk} (h : sh a = sh b) (ha : First a) : First b := by
  have e : ∀ u : List Tk, First u ↔ (sh u).head? = some true := by
    intro u; simp only [First, sh, List.head?_map]
    cases u.head? with
    | none => simp
    | some x => cases x <;> simp
  rw [e, ← h, ← e]; exact ha

/-- The number of code points outside of runs before a position (sec-white-space-syntax). -/
def cst : List Tk → Nat → Nat
  | [], p => p
  | none :: _, 0 => 0
  | none :: w, p + 1 => 1 + cst w p
  | some a :: w, p => cst w (p - a)
/-- The position before the code point with a number (sec-white-space-syntax). -/
def est : List Tk → Nat → Nat
  | [], n => n
  | none :: _, 0 => 0
  | none :: w, n + 1 => 1 + est w n
  | some b :: w, n => b + est w n
/-- The position after a number of code points (sec-white-space-syntax). -/
def eed : List Tk → Nat → Nat
  | [], n => n
  | _ :: _, 0 => 0
  | none :: w, n + 1 => 1 + eed w n
  | some b :: w, n + 1 => b + eed w (n + 1)

theorem eed_zero (w : List Tk) : eed w 0 = 0 := by cases w <;> rfl

theorem eed_succ : ∀ (w : List Tk) (n : Nat), eed w (n + 1) = est w n + 1
  | [], _ => rfl
  | none :: w, 0 => by simp [eed, est, eed_zero]
  | none :: w, n + 1 => by simp only [eed, est, eed_succ w n]; omega
  | some b :: w, n => by simp only [eed, est, eed_succ w n]; omega

theorem est_mono : ∀ (w : List Tk) (n : Nat), est w n + 1 ≤ est w (n + 1)
  | [], _ => Nat.le_refl _
  | none :: w, 0 => by simp only [est]; omega
  | none :: w, n + 1 => by have := est_mono w n; simp only [est]; omega
  | some b :: w, n => by have := est_mono w n; simp only [est]; omega

theorem eed_le (w : List Tk) (n : Nat) : eed w n ≤ est w n := by
  cases n with
  | zero => rw [eed_zero]; omega
  | succ n => rw [eed_succ]; exact est_mono w n

theorem est_zero {w : List Tk} (h : w = [] ∨ First w) : est w 0 = 0 := by
  rcases h with rfl | h
  · rfl
  · cases w with
    | nil => rfl
    | cons x w => cases x with
      | none => rfl
      | some => cases h

/-- **The maps of the two texts agree before a code point** (sec-white-space-syntax). -/
theorem SAt.eq : ∀ {F₁ F₂ : List Tk} {p₁ p₂ : Nat}, SAt F₁ F₂ p₁ p₂ → est F₂ (cst F₁ p₁) = p₂ := by
  rintro F₁ F₂ p₁ p₂ ⟨a₁, a₂, z₁, z₂, rfl, rfl, h, rfl, rfl, f₁, f₂⟩
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | cons => cases h
    | nil =>
      cases z₁ with
      | nil => cases f₁
      | cons x z₁ => cases x with
        | some => cases f₁
        | none => cases z₂ with
          | nil => cases f₂
          | cons y z₂ => cases y with
            | some => cases f₂
            | none => rfl
  | cons x a₁ ih =>
    cases a₂ with
    | nil => cases h
    | cons y a₂ =>
      simp only [sh, List.map_cons, List.cons.injEq] at h
      have ih := ih a₂ h.2
      cases x with
      | none => cases y with
        | none =>
          simp only [List.cons_append, len, Nat.add_comm 1 (len a₁), Nat.add_comm 1 (len a₂), cst]
          rw [Nat.add_comm 1 (cst _ _)]; simp only [est, ih]; omega
        | some => cases h.1
      | some a => cases y with
        | none => cases h.1
        | some b =>
          simp only [List.cons_append, len, cst, est, Nat.add_sub_cancel_left, ih]

/-- **The maps of the two texts agree after a code point** (sec-white-space-syntax). -/
theorem EAt.eq : ∀ {F₁ F₂ : List Tk} {p₁ p₂ : Nat}, EAt F₁ F₂ p₁ p₂ → eed F₂ (cst F₁ p₁) = p₂ := by
  rintro F₁ F₂ p₁ p₂ ⟨a₁, a₂, z₁, z₂, rfl, rfl, h, rfl, rfl, f₁, f₂⟩
  have key : ∀ (a₁ a₂ : List Tk), sh a₁ = sh a₂ → a₁ = [] ∨ Last a₁ →
      eed (a₂ ++ z₂) (cst (a₁ ++ z₁) (len a₁)) = len a₂ ∧
        (a₁ ≠ [] → 0 < cst (a₁ ++ z₁) (len a₁)) := by
    intro a₁
    induction a₁ with
    | nil =>
      intro a₂ h _
      cases a₂ with
      | cons => cases h
      | nil =>
        have : cst z₁ 0 = 0 ∨ True := .inr trivial
        have h0 : cst z₁ 0 = 0 := by
          clear this
          induction z₁ with
          | nil => rfl
          | cons x z ih => cases x <;> simp [cst, ih]
        simp only [List.nil_append, len, h0, eed_zero]
        exact ⟨trivial, fun h => absurd rfl h⟩
    | cons x a₁ ih =>
      intro a₂ h hl
      cases a₂ with
      | nil => cases h
      | cons y a₂ =>
        simp only [sh, List.map_cons, List.cons.injEq] at h
        have hl' : a₁ = [] ∨ Last a₁ := by
          cases a₁ with
          | nil => exact .inl rfl
          | cons z a₁ => exact .inr (by simpa [Last, List.getLast?_cons_cons] using hl)
        have ih := ih a₂ h.2 hl'
        cases x with
        | none => cases y with
          | none =>
            simp only [List.cons_append, len, Nat.add_comm 1 (len a₁), cst]
            rw [Nat.add_comm 1 (cst _ _)]; simp only [eed, ih.1]
            exact ⟨trivial, fun _ => by omega⟩
          | some => cases h.1
        | some a => cases y with
          | none => cases h.1
          | some b =>
            have hne : a₁ ≠ [] := by
              rintro rfl; rcases hl with hl | hl
              · cases hl
              · cases hl
            have := ih.2 hne
            simp only [List.cons_append, len, cst, Nat.add_sub_cancel_left]
            obtain ⟨k, hk⟩ : ∃ k, cst (a₁ ++ z₁) (len a₁) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
            rw [hk] at ih ⊢
            simp only [eed, ih.1]
            exact ⟨trivial, fun _ => by omega⟩
  exact (key a₁ a₂ h (.inr f₁)).1

/-- Positions inside of a sequence of code points (sec-white-space-syntax). -/
theorem sat_ch {a₁ a₂ z₁ z₂ : List Tk} {m k : Nat} (h : sh a₁ = sh a₂) (hz : sh z₁ = sh z₂)
    (hk : k < m ∨ k = m ∧ First z₁) :
    SAt (a₁ ++ (ch m ++ z₁)) (a₂ ++ (ch m ++ z₂)) (len a₁ + k) (len a₂ + k) := by
  have hle : k ≤ m := by omega
  have e : ch m = ch k ++ ch (m - k) := by rw [ch_add]; congr 1; omega
  refine ⟨a₁ ++ ch k, a₂ ++ ch k, ch (m - k) ++ z₁, ch (m - k) ++ z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp only [List.append_assoc]
  · rw [e]; simp only [List.append_assoc]
  · rw [sh_append, sh_append, h]
  · rw [len_append, len_ch]
  · rw [len_append, len_ch]
  · exact first_ch (hk.imp (by omega) (·.2))
  · exact first_ch (hk.imp (by omega) (fun h => h.2.of_sh hz))

theorem eat_ch {a₁ a₂ z₁ z₂ : List Tk} {m k : Nat} (h : sh a₁ = sh a₂) (hle : k ≤ m)
    (hk : 0 < k ∨ Last a₁) :
    EAt (a₁ ++ (ch m ++ z₁)) (a₂ ++ (ch m ++ z₂)) (len a₁ + k) (len a₂ + k) := by
  have e : ch m = ch k ++ ch (m - k) := by rw [ch_add]; congr 1; omega
  refine ⟨a₁ ++ ch k, a₂ ++ ch k, ch (m - k) ++ z₁, ch (m - k) ++ z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp only [List.append_assoc]
  · rw [e]; simp only [List.append_assoc]
  · rw [sh_append, sh_append, h]
  · rw [len_append, len_ch]
  · rw [len_append, len_ch]
  · exact last_ch hk
  · exact last_ch (hk.imp id (fun h' => h'.of_sh h))

/-! ## Corresponding trees with their places -/

/-- The definition of a nonterminal (sec-grammar-notation-productions). -/
def bodyOf (p : Nat) : Expr := (grammar.rules[p]?).getD .any
/-- The expression of a label (sec-grammar-notation-goal). -/
def occ : Label → Expr
  | .nt n => .ref n
  | .ext x => .ext x

/-- A code point is before each child with the label (sec-white-space-syntax). -/
def pvT (p : Nat) (l : Label) : Bool := bef l id (bodyOf p) false
/-- Each child with the label ends after a code point. -/
def enT (p : Nat) (l : Label) : Bool := bef l (lc (occ l)) (bodyOf p) false
/-- Each child with the label starts before a code point. -/
def stT (p : Nat) (l : Label) : Bool := aft l (fc (occ l)) (bodyOf p) false
/-- A code point is after each child with the label. -/
def nxT (p : Nat) (l : Label) : Bool := aft l id (bodyOf p) false

section
variable {S₁ S₂ : Array Nat} {X₁ X₂ : Ext} {F₁ F₂ : List Tk}

/-- The places of two ranges in the token sequences of the texts (sec-white-space-syntax). -/
structure Place (F₁ F₂ : List Tk) (i₁ i₂ : Nat) (m₁ m₂ a₁ a₂ z₁ z₂ : List Tk) : Prop where
  f₁ : F₁ = a₁ ++ (m₁ ++ z₁)
  f₂ : F₂ = a₂ ++ (m₂ ++ z₂)
  a : sh a₁ = sh a₂
  m : sh m₁ = sh m₂
  z : sh z₁ = sh z₂
  l₁ : len a₁ = i₁
  l₂ : len a₂ = i₂

/-- The texts after two positions are the same up to white space, and if `p` holds, they do not go on
    with an incomplete end tag (sec-closed-by-end-tag). -/
def Rst (S₁ S₂ : Array Nat) (p : Prop) (j₁ j₂ : Nat) : Prop :=
  ∃ B, (p → Gd B) ∧ Real (slice S₁ j₁ S₁.size) B ∧ Real (slice S₂ j₂ S₂.size) B

/-- Corresponding children of nodes of the nonterminal `p` (notation.ws.optional): `H` of package
    00-front-03, and the places of the trees. -/
def K (S₁ : Array Nat) (X₁ : Ext) (S₂ : Array Nat) (X₂ : Ext) (F₁ F₂ : List Tk) (p : Nat)
    (t₁ t₂ : PNode) : Prop :=
  ∃ v₁ v₂, t₁ = hid v₁ ∧ t₂ = hid v₂ ∧ DerT S₁ X₁ v₁ ∧ DerT S₂ X₂ v₂ ∧
    itemT S₁ v₁ = itemT S₂ v₂ ∧ itemT S₁ v₁ ≠ .ws ∧
    ∃ a₁ a₂ z₁ z₂, Place F₁ F₂ t₁.start t₂.start (flatT v₁) (flatT v₂) a₁ a₂ z₁ z₂ ∧
      (pvT p t₁.label = true → Last a₁) ∧ (enT p t₁.label = true → Last (a₁ ++ flatT v₁)) ∧
      (stT p t₁.label = true → First (flatT v₁ ++ z₁)) ∧ (nxT p t₁.label = true → First z₁) ∧
      Rst S₁ S₂ (∃ l ∈ inTree, t₁.label = .nt l) t₁.stop t₂.stop

theorem K.h {p : Nat} {t₁ t₂ : PNode} (h : K S₁ X₁ S₂ X₂ F₁ F₂ p t₁ t₂) : H S₁ X₁ S₂ X₂ t₁ t₂ :=
  let ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, _⟩ := h
  ⟨v₁, v₂, h1, h2, h3, h4, h5, h6⟩

/-- Corresponding nodes with their places (notation.ws.optional). -/
structure Q (S₁ : Array Nat) (X₁ : Ext) (S₂ : Array Nat) (X₂ : Ext) (F₁ F₂ : List Tk) (n i₁ j₁ : Nat)
    (c₁ : Forest) (i₂ j₂ : Nat) (c₂ : Forest) : Prop where
  r : Rst S₁ S₂ (n ∈ inTree) j₁ j₂
  n : N S₁ X₁ S₂ X₂ n i₁ j₁ c₁ i₂ j₂ c₂
  p : ∃ a₁ a₂ z₁ z₂, Place F₁ F₂ i₁ i₂ (flatL i₁ j₁ c₁) (flatL i₂ j₂ c₂) a₁ a₂ z₁ z₂

theorem hid_start (t : PNode) : (hid t).start = t.start := by cases t <;> rfl
theorem hid_stop (t : PNode) : (hid t).stop = t.stop := by cases t <;> rfl
theorem hid_label (t : PNode) : (hid t).label = t.label := by cases t <;> rfl

/-- `lc` and `fc` for a tree (sec-white-space-syntax). -/
theorem lc_tree {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {t : PNode}
    (h : DerT S X t) {b : Bool} {u : List Tk} (hb : lc (occ t.label) b = true) (hu : b = true → Last u) :
    Last (u ++ flatT t) := by
  cases t with
  | ext x i j =>
    have := lc_sound hX (MatchT.ext (g := visible) (Γ := []) (x := x) (i := i)) (j := j) (Γ' := [])
      (ts := [.ext x i j]) (by rw [show X x i = some j from h]; rfl) hb hu
    simpa [flatL, PNode.start, PNode.stop, ch] using this
  | node n i j cs =>
    obtain ⟨⟨-, -, b', Γ, Δ, hb', hm⟩, -⟩ := h
    have := lc_sound hX (MatchT.ref (g := visible) (n := n) hb' hm) rfl hb hu
    simpa [flatL, PNode.start, PNode.stop, ch, Grammar.node, visible_hidden] using this

theorem fc_tree {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {t : PNode}
    (h : DerT S X t) {b : Bool} {u : List Tk} (hb : fc (occ t.label) b = true) (hu : b = true → First u) :
    First (flatT t ++ u) := by
  cases t with
  | ext x i j =>
    have := fc_sound hX (MatchT.ext (g := visible) (Γ := []) (x := x) (i := i)) (j := j) (Γ' := [])
      (ts := [.ext x i j]) (by rw [show X x i = some j from h]; rfl) hb hu
    simpa [flatL, PNode.start, PNode.stop, ch] using this
  | node n i j cs =>
    obtain ⟨⟨-, -, b', Γ, Δ, hb', hm⟩, -⟩ := h
    have := fc_sound hX (MatchT.ref (g := visible) (n := n) hb' hm) rfl hb hu
    simpa [flatL, PNode.start, PNode.stop, ch, Grammar.node, visible_hidden] using this

theorem Tiled_snoc : ∀ {xs : Forest} {t : PNode} {i : Nat}, Tiled i xs t.start → t.start ≤ t.stop →
    Tiled i (xs ++ [t]) t.stop
  | [], _, _, h, h' => ⟨h, h', Nat.le_refl _⟩
  | _ :: _, _, _, h, h' => ⟨h.1, h.2.1, Tiled_snoc h.2.2 h'⟩

theorem Tiled_append : ∀ {xs ys : Forest} {i k j : Nat}, Tiled i xs k → Tiled k ys j → Tiled i (xs ++ ys) j
  | [], [], _, _, _, h, h' => Nat.le_trans h h'
  | [], _ :: _, _, _, _, h, h' => ⟨Nat.le_trans h h'.1, h'.2⟩
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, h.2.1, Tiled_append h.2.2 h'⟩

theorem DerL_left {S : Array Nat} {X : Ext} : ∀ {a b : Forest}, DerL S X (a ++ b) → DerL S X a
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, DerL_left h.2⟩

theorem DerL_right {S : Array Nat} {X : Ext} {t : PNode} : ∀ {a b : Forest}, DerL S X (a ++ t :: b) → DerL S X b
  | [], _, h => h.2
  | _ :: _, _, h => DerL_right (a := _) h.2

/-- **The children of corresponding nodes correspond, with their places** (notation.ws.optional). -/
theorem Q.kids (hX₁ : ExtSound External.mayBeEmpty S₁ X₁) (hX₂ : ExtSound External.mayBeEmpty S₂ X₂)
    {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest} (h : Q S₁ X₁ S₂ X₂ F₁ F₂ n i₁ j₁ c₁ i₂ j₂ c₂) :
    All₂ (K S₁ X₁ S₂ X₂ F₁ F₂ n) (hideL c₁) (hideL c₂) := by
  obtain ⟨⟨B, hB, hB₁, hB₂⟩, hN, a₁, a₂, z₁, z₂, hP⟩ := h
  have T₁ := der_tiled hX₁ hN.d₁
  have T₂ := der_tiled hX₂ hN.d₂
  obtain ⟨⟨⟨-, s1, b, Γ, Δ, hb, m1⟩, D₁⟩, ⟨⟨-, s2, b', Γ', Δ', hb', m2⟩, D₂⟩, hi⟩ := hN
  have hbody : bodyOf n = b := by
    simp only [bodyOf, show grammar.rules[n]? = some b from hb, Option.getD_some]
  have go : ∀ (ys₁ ys₂ xs₁ xs₂ : Forest) (k₁ k₂ : Nat), c₁ = xs₁ ++ ys₁ → c₂ = xs₂ ++ ys₂ →
      Tiled i₁ xs₁ k₁ → Tiled k₁ ys₁ j₁ → Tiled i₂ xs₂ k₂ → Tiled k₂ ys₂ j₂ →
      sh (flatL i₁ k₁ xs₁) = sh (flatL i₂ k₂ xs₂) → items S₁ k₁ j₁ ys₁ = items S₂ k₂ j₂ ys₂ →
      All₂ (K S₁ X₁ S₂ X₂ F₁ F₂ n) ((ys₁.filter (!isRun ·)).map hid) ((ys₂.filter (!isRun ·)).map hid) := by
    intro ys₁
    induction ys₁ with
    | nil =>
      intro ys₂ xs₁ xs₂ k₁ k₂ _ _ _ _ _ _ _ he
      cases ys₂ with
      | nil => exact .nil
      | cons => exact absurd he items_nil_cons
    | cons t₁ ys₁ ih =>
      intro ys₂ xs₁ xs₂ k₁ k₂ e₁ e₂ g₁ g₂ g₃ g₄ hs he
      cases ys₂ with
      | nil => exact absurd he.symm items_nil_cons
      | cons t₂ ys₂ =>
        obtain ⟨h1, h2, h3⟩ := items_cons_inj he
        have d₁ : DerT S₁ X₁ t₁ := D₁.mem _ (by rw [e₁]; simp)
        have d₂ : DerT S₂ X₂ t₂ := D₂.mem _ (by rw [e₂]; simp)
        have b₁ := der_le hX₁ d₁
        have b₂ := der_le hX₂ d₂
        have hlen := len_eq h1 (by omega) (by omega)
        have hst : sh (flatT t₁) = sh (flatT t₂) := by rw [sh_flatT hX₁ d₁, sh_flatT hX₂ d₂, h2]
        have q₁ : Tiled i₁ xs₁ t₁.start := by
          have := T₁; rw [e₁] at this; exact (tiled_split this).1
        have q₂ : Tiled i₂ xs₂ t₂.start := by
          have := T₂; rw [e₂] at this; exact (tiled_split this).1
        have r₁ : flatL i₁ t₁.start xs₁ = flatL i₁ k₁ xs₁ ++ ch (t₁.start - k₁) := by
          have := flatL_append g₁ (show Tiled k₁ [] t₁.start from g₂.1); simpa [flatL] using this
        have r₂ : flatL i₂ t₂.start xs₂ = flatL i₂ k₂ xs₂ ++ ch (t₂.start - k₂) := by
          have := flatL_append g₃ (show Tiled k₂ [] t₂.start from g₄.1); simpa [flatL] using this
        have hpre : sh (flatL i₁ t₁.start xs₁) = sh (flatL i₂ t₂.start xs₂) := by
          rw [r₁, r₂, sh_append, sh_append, hs, hlen]
        have w₁ : flatL i₁ t₁.stop (xs₁ ++ [t₁]) = flatL i₁ t₁.start xs₁ ++ flatT t₁ := by
          rw [flatL_split (Tiled_snoc q₁ b₁.1)]
          simp [flatL, ch]
        have w₂ : flatL i₂ t₂.stop (xs₂ ++ [t₂]) = flatL i₂ t₂.start xs₂ ++ flatT t₂ := by
          rw [flatL_split (Tiled_snoc q₂ b₂.1)]
          simp [flatL, ch]
        have rest := ih ys₂ (xs₁ ++ [t₁]) (xs₂ ++ [t₂]) t₁.stop t₂.stop (by simp [e₁]) (by simp [e₂])
          (Tiled_snoc q₁ b₁.1) g₂.2.2 (Tiled_snoc q₂ b₂.1) g₄.2.2
          (by rw [w₁, w₂, sh_append, sh_append, hpre, hst]) h3
        have hr : isRun t₁ = isRun t₂ := by
          have := congrArg isTree h2
          rw [isTree_item, isTree_item] at this; simpa using this
        by_cases hrun : isRun t₁ = true
        · simpa [List.filter_cons, hrun, hr ▸ hrun] using rest
        · rw [Bool.not_eq_true] at hrun
          simp only [List.filter_cons, hrun, hr ▸ hrun, Bool.not_false, ite_true, List.map_cons]
          refine .cons ⟨t₁, t₂, rfl, rfl, d₁, d₂, h2, ?_, a₁ ++ flatL i₁ t₁.start xs₁,
            a₂ ++ flatL i₂ t₂.start xs₂, flatL t₁.stop j₁ ys₁ ++ z₁, flatL t₂.stop j₂ ys₂ ++ z₂,
            ⟨?_, ?_, ?_, hst, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?rest⟩ rest
          case rest =>
            rw [hid_stop, hid_stop, hid_label]
            refine ⟨cL S₁ t₁.stop j₁ ys₁ ++ B, ?_, ?_, ?_⟩
            · rintro ⟨l, hl, hl'⟩
              have hp := List.all_eq_true.mp (List.all_eq_true.mp foll_table n
                (List.mem_range.mpr (lt_of_getElem? hb))) l hl
              rw [show grammar.rules[n]? = some b from hb] at hp
              exact foll_sound hX₁ m1 rfl hp (fun h => hB (by simpa using h)) e₁ hl'
            · rw [slice_append S₁ g₂.2.2.le s1]
              exact real_L hX₁ (DerL_right (e₁ ▸ D₁)) g₂.2.2 s1 hB₁
            · rw [slice_append S₂ g₄.2.2.le s2, show cL S₁ t₁.stop j₁ ys₁ = cL S₂ t₂.stop j₂ ys₂ from congrArg cIs h3]
              exact real_L hX₂ (DerL_right (e₂ ▸ D₂)) g₄.2.2 s2 hB₂
          · intro h
            have := isTree_item S₁ t₁
            rw [h, hrun] at this; cases this
          · rw [hP.f₁, e₁, flatL_split (e₁ ▸ T₁)]; simp
          · rw [hP.f₂, e₂, flatL_split (e₂ ▸ T₂)]; simp
          · rw [sh_append, sh_append, hP.a, hpre]
          · rw [sh_append, sh_append, hP.z, sh_flatL hX₁ (DerL_right (e₁ ▸ D₁)) g₂.2.2 s1,
              sh_flatL hX₂ (DerL_right (e₂ ▸ D₂)) g₄.2.2 s2, h3]
          · rw [len_append, hP.l₁, len_flatL hX₁ (DerL_left (e₁ ▸ D₁)) q₁, hid_start]
            have := q₁.le; omega
          · rw [len_append, hP.l₂, len_flatL hX₂ (DerL_left (e₂ ▸ D₂)) q₂, hid_start]
            have := q₂.le; omega
          all_goals
            intro h
            simp only [pvT, enT, stT, nxT, hbody, hid_label] at h
          · obtain ⟨b', h4, h5⟩ := bef_sound hX₁ m1 rfl (u := a₁) h (by simp) e₁ rfl
            exact h5 h4
          · obtain ⟨b', h4, h5⟩ := bef_sound hX₁ m1 rfl (u := a₁) h (by simp) e₁ rfl
            exact lc_tree hX₁ d₁ h4 h5
          · obtain ⟨b', h4, h5⟩ := aft_sound hX₁ m1 rfl (u := z₁) h (by simp) e₁ rfl
            exact fc_tree hX₁ d₁ h4 h5
          · obtain ⟨b', h4, h5⟩ := aft_sound hX₁ m1 rfl (u := z₁) h (by simp) e₁ rfl
            exact h5 h4
  have := go c₁ c₂ [] [] i₁ i₂ rfl rfl (Nat.le_refl _) T₁ (Nat.le_refl _) T₂ (by simp [flatL]) hi
  rwa [← hideL_filter D₁, ← hideL_filter D₂] at this

end

end SvelteSyntax.Pkg00Front16
