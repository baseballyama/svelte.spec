/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: what the skeleton of a match says about the
  source text (sec-grammar-notation-goal). The construction of the abstract syntax
  (`SvelteSyntax/Build.lean`) reads the source text besides the parse tree; this file proves, from
  the productions, that everything it reads there is in the skeleton: the text of the nonterminals
  that use neither `_` nor `__`, the text between the expressions of an attribute value, the code
  points after a start tag.
-/
import SvelteSyntax.Pkg00Front03Transfer

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-! ## Inversion of Match -/

section inversion
variable {g : Grammar} {S : Array Nat} {X : Ext} {i k : Nat} {Γ Γ' : Env} {ts : Forest}

/-- A match of a sequence is two matches (sec-match step 7). -/
theorem seq_inv {a b : Expr} (h : MatchT g S X (.seq a b) i Γ (some (k, Γ', ts))) :
    ∃ j Γ₁ u v, MatchT g S X a i Γ (some (j, Γ₁, u)) ∧ MatchT g S X b j Γ₁ (some (k, Γ', v)) ∧
      ts = u ++ v := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | seqFail => cases ho
  | @seqOk _ _ _ _ _ _ _ r h1 h2 =>
    cases r with
    | none => cases ho
    | some p => cases ho; exact ⟨_, _, _, _, h1, h2, rfl⟩

/-- A match of a choice is a match of one alternative, after failures (sec-match step 8). -/
theorem choice_inv {a b : Expr} (h : MatchT g S X (.choice a b) i Γ (some (k, Γ', ts))) :
    MatchT g S X a i Γ (some (k, Γ', ts)) ∨
      MatchT g S X a i Γ none ∧ MatchT g S X b i Γ (some (k, Γ', ts)) := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | choiceOk h => exact .inl (ho ▸ h)
  | choiceNext h1 h2 => exact .inr ⟨h1, ho ▸ h2⟩

/-- A failure of a choice is a failure of both alternatives (sec-match step 8). -/
theorem choice_none {a b : Expr} (h : MatchT g S X (.choice a b) i Γ none) :
    MatchT g S X a i Γ none ∧ MatchT g S X b i Γ none := by
  generalize ho : (none : Option (Nat × Env × Forest)) = o at h
  cases h with
  | choiceOk h => cases ho
  | choiceNext h1 h2 => subst ho; exact ⟨h1, h2⟩

/-- A match of a literal (sec-match step 1). -/
theorem lit_inv {cps : List Nat} {ci : Bool}
    (h : MatchT g S X (.lit cps ci) i Γ (some (k, Γ', ts))) :
    litAt S ci cps i = true ∧ k = i + cps.length ∧ Γ' = Γ ∧ ts = [] := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | lit =>
    unfold litStep at ho
    split at ho
    · rename_i h; cases ho; exact ⟨h, rfl, rfl, rfl⟩
    · cases ho

/-- A match of a capture (sec-match step 6). -/
theorem capture_inv {x : Nat} {e : Expr}
    (h : MatchT g S X (.capture x e) i Γ (some (k, Γ', ts))) :
    ∃ Γ₁, MatchT g S X e i Γ (some (k, Γ₁, ts)) := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | @capture _ _ _ _ r h =>
    cases r with
    | none => cases ho
    | some p => cases ho; exact ⟨_, h⟩

/-- A match of a lookahead (sec-match step 12). -/
theorem and_inv {e : Expr} (h : MatchT g S X (.and e) i Γ (some (k, Γ', ts))) :
    k = i ∧ Γ' = Γ ∧ ts = [] ∧ ∃ p, MatchT g S X e i Γ (some p) := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | @and _ _ _ r h =>
    cases r with
    | none => cases ho
    | some p => cases ho; exact ⟨rfl, rfl, rfl, p, h⟩

/-- A match of a negative lookahead (sec-match step 13). -/
theorem not_inv {e : Expr} (h : MatchT g S X (.not e) i Γ (some (k, Γ', ts))) :
    k = i ∧ Γ' = Γ ∧ ts = [] ∧ MatchT g S X e i Γ none := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | @not _ _ _ r h =>
    cases r with
    | none => cases ho; exact ⟨rfl, rfl, rfl, h⟩
    | some p => cases ho

/-- A failure of a nonterminal is a failure of its definition (sec-match step 3). -/
theorem ref_none {n : Nat} (h : MatchT g S X (.ref n) i Γ none) :
    ∃ b, g.rules[n]? = some b ∧ MatchT g S X b i Γ none := by
  generalize ho : (none : Option (Nat × Env × Forest)) = o at h
  cases h with
  | @ref _ b _ _ r hb hm =>
    cases r with
    | none => exact ⟨b, hb, hm⟩
    | some p => cases ho

/-- A match of a class (sec-match step 2). -/
theorem cls_inv {neg : Bool} {rs : List (Nat × Nat)}
    (h : MatchT g S X (.cls neg rs) i Γ (some (k, Γ', ts))) :
    ∃ c, S[i]? = some c ∧ (inRanges c rs != neg) = true ∧ k = i + 1 ∧ ts = [] := by
  generalize ho : some (k, Γ', ts) = o at h
  cases h with
  | cls =>
    unfold clsStep at ho
    split at ho
    · rename_i c hc
      split at ho
      · rename_i h; cases ho; exact ⟨c, hc, h, rfl, rfl⟩
      · cases ho
    · cases ho

/-- A repetition of a class that ended is not followed by a code point of the class
    (sec-match step 10). -/
theorem star_cls_stop {neg : Bool} {rs : List (Nat × Nat)} {e : Expr} {r : Option (Nat × Env × Forest)}
    (h : MatchT g S X e i Γ r) (he : e = .star (.cls neg rs)) :
    ∀ {k Γ' ts}, r = some (k, Γ', ts) → ∀ c, S[k]? = some c → (inRanges c rs != neg) = false := by
  induction h with
  | starDone h =>
    intro k Γ' ts hr c hc
    cases hr; cases he
    generalize ho : (none : Option (Nat × Env × Forest)) = o at h
    cases h with
    | cls =>
      unfold clsStep at ho
      rw [hc] at ho
      dsimp only at ho
      split at ho
      · cases ho
      · rename_i h; simpa using h
  | @starStep _ _ _ _ _ _ r _ _ _ ih =>
    intro k Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih he rfl
  | _ => cases he

end inversion

/-! ## Texts -/

/-- A code point of a range of the text (sec-grammar-notation-semantics). -/
theorem slice_get (S : Array Nat) (i j k : Nat) :
    (slice S i j)[k]? = if k < j - i then S[i + k]? else none := by
  simp only [slice, Array.getElem?_toList, Array.getElem?_extract]
  split <;> split <;> first | rfl | (rename_i h1 h2; first | omega | skip)
  all_goals (rw [Array.getElem?_eq_none]; omega)

/-- The length of a range of the text (sec-grammar-notation-semantics). -/
theorem slice_length (S : Array Nat) {i j : Nat} (h : j ≤ S.size) :
    (slice S i j).length = j - i := by
  simp only [slice, Array.length_toList, Array.size_extract]; omega

/-- A literal depends on the code points at its place only (sec-match step 1). -/
theorem litAt_ext {S₁ S₂ : Array Nat} {ci : Bool} : ∀ {cps : List Nat} {a b : Nat},
    (∀ k < cps.length, S₁[a + k]? = S₂[b + k]?) → litAt S₁ ci cps a = litAt S₂ ci cps b
  | [], _, _, _ => rfl
  | c :: cs, a, b, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    have ih := litAt_ext (S₁ := S₁) (S₂ := S₂) (ci := ci) (cps := cs) (a := a + 1) (b := b + 1)
      (fun k hk => by
        have := h (k + 1) (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
    simp only [litAt, h0, ih]

/-- A case-sensitive literal at a place is that text (sec-match step 1). -/
theorem litAt_get {S : Array Nat} : ∀ {cps : List Nat} {a : Nat}, litAt S false cps a = true →
    ∀ k < cps.length, S[a + k]? = cps[k]?
  | [], _, _, _, hk => by cases hk
  | c :: cs, a, h, k, hk => by
    unfold litAt at h
    split at h
    · rename_i d hd
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h
      cases k with
      | zero => simpa [h.1] using hd
      | succ k =>
        have := litAt_get h.2 k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    · cases h

/-- The text of a case-sensitive literal (sec-match step 1). -/
theorem litAt_slice {S : Array Nat} {cps : List Nat} {a : Nat} (h : litAt S false cps a = true) :
    slice S a (a + cps.length) = cps := by
  apply List.ext_getElem?
  intro k
  rw [slice_get]
  split
  · rename_i hk; exact litAt_get h k (by omega)
  · rename_i hk; rw [List.getElem?_eq_none]; omega

mutual
/-- The code points of an item without its white space (sec-grammar-notation-goal). -/
def textI : Item → List Nat
  | .char c => [c]
  | .ws => []
  | .ext _ t => t
  | .node _ its => textL its
/-- The code points of items without their white space (sec-grammar-notation-goal). -/
def textL : List Item → List Nat
  | [] => []
  | a :: as => textI a ++ textL as
end

/-- The text of two sequences of items (sec-grammar-notation-goal). -/
theorem textL_append (a b : List Item) : textL (a ++ b) = textL a ++ textL b := by
  induction a with
  | nil => simp [textL]
  | cons t ts ih => simp [textL, ih]

/-- The text of code points (sec-grammar-notation-goal). -/
theorem textL_chars (cs : List Nat) : textL (cs.map .char) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [textL, textI, ih]

/-- The nonterminals whose definitions use neither `_` nor `__`, at any depth
    (sec-white-space-syntax: "white space is allowed only where a production uses `_` or `__`"). -/
def solidNts : List Nat :=
  [2, 3, 4, 5, 7, 8, 11, 12, 17, 18, 20, 22, 30, 57, 60, 63, 97, 98, 99, 100, 103, 104, 105, 108,
   112, 115, 134, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 157, 160, 161, 162, 163, 164,
   165, 168, 170, 171, 178, 179]

/-- Whether `e` uses only nonterminals of `solidNts`; the lookaheads consume nothing
    (sec-white-space-syntax). -/
def solidE : Expr → Bool
  | .ref n => solidNts.contains n
  | .capture _ e | .opt e | .star e | .plus e => solidE e
  | .seq a b | .choice a b => solidE a && solidE b
  | _ => true

/-- The definitions of `solidNts` use only `solidNts` (sec-white-space-syntax). -/
theorem solid_table : (List.range grammar.rules.size).all (fun n =>
    !solidNts.contains n || solidE ((grammar.rules[n]?).getD .any)) = true := by decide +kernel

/-- `solid_table` for one production (sec-white-space-syntax). -/
theorem solid_rule {n : Nat} {b : Expr} (hb : visible.rules[n]? = some b)
    (hn : solidNts.contains n = true) : solidE b = true := by
  have hb : grammar.rules[n]? = some b := hb
  have := List.all_eq_true.mp solid_table n (List.mem_range.mpr (lt_of_getElem? hb))
  rw [hb, hn] at this
  exact this

section match_
variable {S : Array Nat} {X : Ext}

/-- **The text of a construct that uses neither `_` nor `__` is in the skeleton**
    (sec-white-space-syntax, sec-grammar-notation-goal). -/
theorem solid_text (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → solidE e = true → textL (items S i j ts) = slice S i j := by
  have nil : ∀ a : Nat, textL (items S a a []) = slice S a a := fun a => textL_chars _
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; exact textL_chars _
  | @ext x i Γ =>
    intro j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    simp [items, itemT, PNode.start, PNode.stop, textL, textI, slice, List.extract_eq_take_drop]
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      have hn : ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace) := by
        rintro (rfl | rfl) <;> revert hs <;> decide
      simp only [Bool.false_eq_true, ite_false, items_node, itemT, hn]
      simpa [textL, textI] using ih rfl (solid_rule hb hs)
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hs
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hs
    simp only [solidE, Bool.and_eq_true] at hs
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rw [items_append S t1 t2, textL_append, ih₁ rfl hs.1, ih₂ rfl hs.2,
        slice_append S t1.le t2.le]
  | choiceOk _ ih =>
    intro j Γ' ts hr hs; simp only [solidE, Bool.and_eq_true] at hs; exact ih hr hs.1
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr hs; simp only [solidE, Bool.and_eq_true] at hs; exact ih₂ hr hs.2
  | optOk _ ih => intro j Γ' ts hr hs; exact ih hr hs
  | optNone => intro _ _ _ hr _; cases hr; exact nil _
  | starDone => intro _ _ _ hr _; cases hr; exact nil _
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      have t1 := tiled_of_match visible_hidden hX h1 rfl
      have t2 := tiled_of_match visible_hidden hX h2 rfl
      rw [items_append S t1 t2, textL_append, ih₁ rfl hs, ih₂ rfl hs,
        slice_append S t1.le t2.le]
  | plus _ ih => intro j Γ' ts hr hs; exact ih hr (by simpa [solidE] using hs)
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr _
    cases r with
    | none => cases hr
    | some p => cases hr; exact nil _
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr _
    cases r with
    | none => cases hr; exact nil _
    | some p => cases hr

/-- Whether every nonterminal that `e` uses itself has a label that `ok` accepts
    (sec-grammar-notation-goal); the lookaheads have no trees. -/
def treesE (ok : Label → Bool) : Expr → Bool
  | .ref n => ok (.nt n)
  | .ext x => ok (.ext x)
  | .capture _ e | .opt e | .star e | .plus e => treesE ok e
  | .seq a b | .choice a b => treesE ok a && treesE ok b
  | _ => true

/-- The labels of the trees of a match (sec-grammar-notation-goal). -/
theorem trees_all {ok : Label → Bool} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → treesE ok e = true → ∀ t ∈ ts, ok t.label = true := by
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr _
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; intro t ht; cases ht
  | @ext x i Γ =>
    intro j Γ' ts hr hs t ht
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr; cases h
    rw [List.mem_singleton] at ht; subst ht; exact hs
  | @ref n b i Γ r hb hm ih =>
    intro j Γ' ts hr hs t ht
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at ht
      subst ht; exact hs
  | @capture x e i Γ r _ ih =>
    intro j Γ' ts hr hs
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih rfl hs
  | seqFail => intro _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hs t ht
    simp only [treesE, Bool.and_eq_true] at hs
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rcases List.mem_append.mp ht with ht | ht
      · exact ih₁ rfl hs.1 t ht
      · exact ih₂ rfl hs.2 t ht
  | choiceOk _ ih =>
    intro j Γ' ts hr hs; simp only [treesE, Bool.and_eq_true] at hs; exact ih hr hs.1
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr hs; simp only [treesE, Bool.and_eq_true] at hs; exact ih₂ hr hs.2
  | optOk _ ih => intro j Γ' ts hr hs; exact ih hr hs
  | optNone => intro _ _ _ hr _ t ht; cases hr; cases ht
  | starDone => intro _ _ _ hr _ t ht; cases hr; cases ht
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro j Γ' ts hr hs t ht
    cases r with
    | none => cases hr
    | some p =>
      cases hr
      rcases List.mem_append.mp ht with ht | ht
      · exact ih₁ rfl hs t ht
      · exact ih₂ rfl hs t ht
  | plus _ ih => intro j Γ' ts hr hs; exact ih hr (by simpa [treesE] using hs)
  | @and _ _ _ r _ _ =>
    intro j Γ' ts hr _ t ht
    cases r with
    | none => cases hr
    | some p => cases hr; cases ht
  | @not _ _ _ r _ _ =>
    intro j Γ' ts hr _ t ht
    cases r with
    | none => cases hr; cases ht
    | some p => cases hr

end match_

/-! ## Reading the source text from the items -/

/-- The item of a tree is not a code point (sec-grammar-notation-goal). -/
theorem itemT_ne_char (S : Array Nat) (t : PNode) (c : Nat) : itemT S t ≠ .char c := by
  cases t with
  | node => simp only [itemT]; split <;> simp
  | ext => simp [itemT]

/-- The first code point of a nonempty range (sec-grammar-notation-semantics). -/
theorem slice_cons {S : Array Nat} {i j c : Nat} {r : List Nat} (h : slice S i j = c :: r) :
    S[i]? = some c ∧ i < j ∧ slice S (i + 1) j = r := by
  have h0 := slice_get S i j 0
  rw [h] at h0
  simp only [List.getElem?_cons_zero, Nat.add_zero] at h0
  split at h0
  · rename_i hk
    refine ⟨h0.symm, by omega, ?_⟩
    apply List.ext_getElem?
    intro k
    have hk' := slice_get S i j (k + 1)
    rw [h, List.getElem?_cons_succ] at hk'
    rw [slice_get, hk', Nat.add_assoc, Nat.add_comm 1 k]
    by_cases hl : k < j - (i + 1)
    · rw [ite_eq_left hl, ite_eq_left (by omega)]
    · rw [ite_eq_right hl, ite_eq_right (by omega)]
  · cases h0

/-- If the items begin with a code point, it is the source text there
    (sec-grammar-notation-goal). -/
theorem items_uncons {S : Array Nat} {i j c : Nat} {ts : Forest} {r : List Item}
    (h : items S i j ts = .char c :: r) (ht : Tiled i ts j) :
    S[i]? = some c ∧ i < j ∧ items S (i + 1) j ts = r ∧ Tiled (i + 1) ts j := by
  cases ts with
  | nil =>
    simp only [items] at h
    cases hs : slice S i j with
    | nil => rw [hs] at h; cases h
    | cons d ds =>
      rw [hs, List.map_cons] at h
      cases h
      obtain ⟨h1, h2, h3⟩ := slice_cons hs
      exact ⟨h1, h2, by simp only [items, h3], h2⟩
  | cons t ts =>
    simp only [items] at h
    cases hs : slice S i t.start with
    | nil =>
      rw [hs, List.map_nil, List.nil_append] at h
      exact absurd (List.cons.inj h).1 (itemT_ne_char S t c)
    | cons d ds =>
      rw [hs, List.map_cons, List.cons_append] at h
      cases h
      obtain ⟨h1, h2, h3⟩ := slice_cons hs
      have := ht.2.2.le
      have := ht.2.1
      exact ⟨h1, by omega, by simp only [items, h3], h2, ht.2.1, ht.2.2⟩

/-- If the items begin with a literal, it is the source text there (sec-match step 1). -/
theorem items_lit {S : Array Nat} {j : Nat} {ts : Forest} {r : List Item} :
    ∀ {cps : List Nat} {i : Nat}, items S i j ts = cps.map .char ++ r → Tiled i ts j →
      litAt S false cps i = true
  | [], _, _, _ => rfl
  | c :: cs, i, h, ht => by
    obtain ⟨h1, -, h2, h3⟩ := items_uncons (by simpa using h) ht
    simp [litAt, h1, items_lit h2 h3]

/-- A forest whose items are all code points has no trees (sec-grammar-notation-goal). -/
theorem items_chars {S : Array Nat} {i j : Nat} {ts : Forest} {l : List Nat}
    (h : items S i j ts = l.map .char) : ts = [] ∧ slice S i j = l := by
  have inj : ∀ {a b : List Nat}, a.map Item.char = b.map Item.char → a = b := by
    intro a b h
    exact (List.map_inj_right (fun x y h => by cases h; rfl)).mp h
  cases ts with
  | nil => exact ⟨rfl, inj h⟩
  | cons t ts =>
    have hm : itemT S t ∈ l.map Item.char := by
      rw [← h]; simp [items]
    obtain ⟨c, -, hc⟩ := List.mem_map.mp hm
    exact absurd hc.symm (itemT_ne_char S t c)

/-- A node among the items is a tree of the forest (sec-grammar-notation-goal). -/
theorem items_mem {S : Array Nat} {n : Nat} {cs : List Item} : ∀ {ts : Forest} {i j : Nat},
    Item.node n cs ∈ items S i j ts → ∃ t ∈ ts, t.label = .nt n
  | [], i, j, h => by simp [items] at h
  | t :: ts, i, j, h => by
    simp only [items, List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨_, _, h⟩ | h | h
    · cases h
    · refine ⟨t, List.mem_cons_self .., ?_⟩
      cases t with
      | node m a b cs' =>
        simp only [itemT] at h
        split at h
        · cases h
        · cases h; rfl
      | ext => simp [itemT] at h
    · obtain ⟨u, hu, hl⟩ := items_mem h
      exact ⟨u, List.mem_cons_of_mem _ hu, hl⟩

/-- The code points of a literal are its items (sec-match step 1). -/
theorem items_of_lit {S : Array Nat} {X : Ext} {cps : List Nat} {i j : Nat} {Γ Γ' : Env}
    {ts : Forest} (h : MatchT visible S X (.lit cps false) i Γ (some (j, Γ', ts))) :
    items S i j ts = cps.map .char := by
  obtain ⟨h1, rfl, -, rfl⟩ := lit_inv h
  simp only [items, litAt_slice h1]

section
variable {S : Array Nat} {X : Ext}

/-- The items of a sequence (sec-match step 7). -/
theorem items_seq (hX : ExtSound External.mayBeEmpty S X) {a b : Expr} {i k : Nat} {Γ Γ' : Env}
    {ts : Forest} (h : MatchT visible S X (.seq a b) i Γ (some (k, Γ', ts))) :
    ∃ j Γ₁ u v, MatchT visible S X a i Γ (some (j, Γ₁, u)) ∧
      MatchT visible S X b j Γ₁ (some (k, Γ', v)) ∧ ts = u ++ v ∧
      items S i k ts = items S i j u ++ items S j k v ∧ Tiled i u j ∧ Tiled j v k := by
  obtain ⟨j, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
  have t1 := tiled_of_match visible_hidden hX h1 rfl
  have t2 := tiled_of_match visible_hidden hX h2 rfl
  exact ⟨j, Γ₁, u, v, h1, h2, rfl, items_append S t1 t2, t1, t2⟩

/-! ## After a start tag -/

/-- The items after a start tag begin with `>` or `/>` (sec-elements-syntax). -/
def Gt (q : List Item) : Prop :=
  (∃ r, q = .char 62 :: r) ∨ ∃ r, q = .char 47 :: .char 62 :: r

/-- Whether every match of `e` begins with `>` or `/>` (sec-elements-syntax). -/
def startGt : Expr → Bool
  | .lit [62] false | .lit [47, 62] false => true
  | .seq (.opt (.lit [47] false)) (.lit [62] false) => true
  | .seq a _ => startGt a
  | .choice a b => startGt a && startGt b
  | _ => false

/-- The meaning of `startGt` (sec-elements-syntax). -/
theorem gt_items (hX : ExtSound External.mayBeEmpty S X) : ∀ {e : Expr} {i j : Nat} {Γ Γ' : Env}
    {ts : Forest}, startGt e = true → MatchT visible S X e i Γ (some (j, Γ', ts)) →
      Gt (items S i j ts) := by
  have app : ∀ {p q : List Item}, Gt p → Gt (p ++ q) := by
    rintro p q (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact .inl ⟨r ++ q, rfl⟩
    · exact .inr ⟨r ++ q, rfl⟩
  intro e
  fun_induction startGt e with
  | case1 => intro i j Γ Γ' ts _ h; rw [items_of_lit h]; exact .inl ⟨[], rfl⟩
  | case2 => intro i j Γ Γ' ts _ h; rw [items_of_lit h]; exact .inr ⟨[], rfl⟩
  | case3 =>
    intro i j Γ Γ' ts _ h
    obtain ⟨m, Γ₁, u, v, h1, h2, -, hi, -, -⟩ := items_seq hX h
    rw [hi, items_of_lit h2]
    generalize ho : some (m, Γ₁, u) = o at h1
    cases h1 with
    | optOk h1 => cases ho; rw [items_of_lit h1]; exact .inr ⟨[], rfl⟩
    | optNone => cases ho; rw [items_empty]; exact .inl ⟨[], rfl⟩
  | case4 a b _ ih =>
    intro i j Γ Γ' ts hs h
    obtain ⟨m, Γ₁, u, v, h1, h2, -, hi, -, -⟩ := items_seq hX h
    rw [hi]; exact app (ih hs h1)
  | case5 a b ih1 ih2 =>
    intro i j Γ Γ' ts hs h
    simp only [Bool.and_eq_true] at hs
    rcases choice_inv h with h | ⟨-, h⟩
    · exact ih1 hs.1 h
    · exact ih2 hs.2 h
  | case6 => intro _ _ _ _ _ hs; cases hs

/-- Whether `e` uses no `StartTag` itself (sec-elements-syntax). -/
def noTag (e : Expr) : Bool := treesE (fun l => decide (l ≠ .nt NT.StartTag)) e

/-- Whether everything in `e` after a `StartTag` satisfies `φ` (sec-elements-syntax). -/
def after (φ : Expr → Bool) : Expr → Bool
  | .seq a b => if a = .ref NT.StartTag then φ b && noTag b else noTag a && after φ b
  | .choice a b => after φ a && after φ b
  | e => noTag e

/-- The meaning of `after` (sec-elements-syntax): what `φ` says about a match holds for the items
    after a start tag. -/
theorem after_items (hX : ExtSound External.mayBeEmpty S X) {φ : Expr → Bool}
    {Q : List Item → Prop}
    (hφ : ∀ {e i j Γ Γ' ts}, φ e = true → MatchT visible S X e i Γ (some (j, Γ', ts)) →
      Q (items S i j ts)) : ∀ {e : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest},
    after φ e = true → MatchT visible S X e i Γ (some (j, Γ', ts)) →
      ∀ p cs q, items S i j ts = p ++ .node NT.StartTag cs :: q → Q q := by
  have none : ∀ {e : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}, noTag e = true →
      MatchT visible S X e i Γ (some (j, Γ', ts)) → ∀ cs,
        Item.node NT.StartTag cs ∉ items S i j ts := by
    intro e i j Γ Γ' ts hn h cs hm
    obtain ⟨t, ht, hl⟩ := items_mem hm
    have := trees_all h rfl hn t ht
    simp [hl] at this
  intro e
  induction e with
  | seq a b _ ihb =>
    intro i j Γ Γ' ts hs h p cs q he
    obtain ⟨m, Γ₁, u, v, h1, h2, -, hi, -, -⟩ := items_seq hX h
    rw [hi] at he
    simp only [after] at hs
    split at hs
    · rename_i ha
      subst ha
      rw [Bool.and_eq_true] at hs
      obtain ⟨_, _, cs', _, rfl, _, _⟩ := visible_ref h1
      rw [items_node] at he
      cases p with
      | nil => cases he; exact hφ hs.1 h2
      | cons x p =>
        have : Item.node NT.StartTag cs ∈ items S m j v := by
          have := (List.cons.inj he).2
          have : items S m j v = p ++ Item.node NT.StartTag cs :: q := this
          rw [this]; simp
        exact absurd this (none hs.2 h2 cs)
    · rw [Bool.and_eq_true] at hs
      rcases List.append_eq_append_iff.mp he with ⟨p', rfl, h3⟩ | ⟨p', h3, h4⟩
      · exact ihb hs.2 h2 p' cs q h3
      · cases p' with
        | nil =>
          simp only [List.nil_append] at h4
          exact ihb hs.2 h2 [] cs q (by simpa using h4.symm)
        | cons x p' =>
          cases h4
          exact absurd (by rw [h3]; simp) (none hs.1 h1 cs)
  | choice a b iha ihb =>
    intro i j Γ Γ' ts hs h
    simp only [after, Bool.and_eq_true] at hs
    rcases choice_inv h with h | ⟨-, h⟩
    · exact iha hs.1 h
    · exact ihb hs.2 h
  | _ =>
    intro i j Γ Γ' ts hs h p cs q he
    exact absurd (by rw [he]; simp) (none hs h cs)

/-- **After the start tag of every element comes `>` or `/>`** (sec-elements-syntax,
    sec-component-elements-syntax, sec-special-elements-syntax-grammar,
    sec-svelte-options-syntax). -/
theorem after_table : [NT.SvelteOptionsElement, NT.RegularElement, NT.RegularElementOmittedEnd,
    NT.ComponentElement, NT.SpecialElementTag].all
      (fun n => after startGt ((grammar.rules[n]?).getD .any)) = true := by decide +kernel

/-! ## Raw text elements -/

/-- Whether `e` uses no `ElementName` itself (sec-elements-syntax). -/
def noName (e : Expr) : Bool := treesE (fun l => decide (l ≠ .nt NT.ElementName)) e

/-- Whether every match of `e` begins with a code point other than `s`
    (sec-implicitly-closed-elements). -/
def headNotS : Expr → Bool
  | .lit (c :: _) false => c != 115
  | .choice a b => headNotS a && headNotS b
  | _ => false

/-- The meaning of `headNotS` (sec-implicitly-closed-elements). -/
theorem headNotS_get : ∀ {e : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}, headNotS e = true →
    MatchT visible S X e i Γ (some (j, Γ', ts)) → S[i]? ≠ some 115 := by
  intro e
  fun_induction headNotS e with
  | case1 c cs =>
    intro i j Γ Γ' ts hs h hc
    have h1 := (lit_inv h).1
    simp only [litAt, hc, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h1
    rw [← h1.1] at hs; cases hs
  | case2 a b ih1 ih2 =>
    intro i j Γ Γ' ts hs h
    rw [Bool.and_eq_true] at hs
    rcases choice_inv h with h | ⟨-, h⟩
    · exact ih1 hs.1 h
    · exact ih2 hs.2 h
  | case3 => intro _ _ _ _ _ hs; cases hs

/-- The part of a regular element after `<` (sec-elements-syntax): its name, then `r`. -/
def named (r : Expr) : Expr := .seq (.capture 0 (.ref NT.ElementName)) r

/-- Whether an alternative of `RegularElement` (sec-elements-syntax) cannot be an element whose
    name begins with `s`, or has only code points after its start tag; or it is the last one,
    which excludes the names `script` and `style` (sec-raw-text-elements). -/
def altOk : Expr → Bool
  | .seq (.and l) (.seq (.lit [60] false) (.seq (.capture 0 (.ref n)) r)) =>
    n == NT.ElementName && noName r && (after noNodes r ||
      match l with
      | .seq (.lit [60] false) (.seq b (.ref 23)) => headNotS b
      | _ => false)
  | .seq (.lit [60] false) (.seq (.not (.ref 28)) (.seq (.capture 0 (.ref n)) r)) =>
    n == NT.ElementName && noName r
  | _ => false

/-- `altOk` for every alternative of a choice (sec-elements-syntax). -/
def altsOk : Expr → Bool
  | .choice a b => altOk a && altsOk b
  | e => altOk e

/-- The alternatives of `RegularElement` satisfy `altOk` (sec-elements-syntax). -/
theorem alts_table : altsOk ((grammar.rules[NT.RegularElement]?).getD .any) = true := by
  decide +kernel

/-- The end of a match of `ElementName` satisfies `ElementNameEnd` (sec-elements-syntax). -/
theorem name_end {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT visible S X (.ref NT.ElementName) i Γ (some (j, Γ', ts))) {Δ : Env} :
    ¬ MatchT visible S X (.ref 23) j Δ none := by
  intro hn
  obtain ⟨b, _, _, hb, -, -, h⟩ := visible_ref h
  have hb' : grammar.rules[NT.ElementName]? = some rule22 := by decide +kernel
  rw [hb'] at hb; cases hb
  have hstop : ∀ c, S[j]? = some c → inRanges c wsRanges = true ∨ c = 47 ∨ c = 62 := by
    generalize ho : some (j, _, _) = o at h
    generalize he : rule22 = e at h
    cases h with
    | plus h =>
      cases he; subst ho
      obtain ⟨m, Γ₁, u, v, h1, h2, -⟩ := seq_inv h
      intro c hc
      have := star_cls_stop h2 rfl rfl c hc
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_eq_false_iff_eq,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, wsRanges, rule0] at this ⊢
      omega
    | _ => cases he
  obtain ⟨b, hb, hm⟩ := ref_none hn
  have hb' : visible.rules[23]? = some rule23 := by
    show grammar.rules[23]? = some rule23
    decide +kernel
  rw [hb'] at hb; cases hb
  obtain ⟨n1, hm⟩ := choice_none hm
  obtain ⟨n2, hm⟩ := choice_none hm
  obtain ⟨n3, n4⟩ := choice_none hm
  cases hc : S[j]? with
  | none =>
    refine absurd ((MatchT.not (MatchT.any (g := visible) (S := S) (X := X) (i := j) (Γ := Δ))).det
      n4) ?_
    have : ¬ j < S.size := by
      intro h; rw [Array.getElem?_eq_getElem h] at hc; cases hc
    simp [anyStep, this]
  | some c =>
    rcases hstop c hc with h1 | rfl | rfl
    · have := (required_iff (S := S) (X := X) j Δ none).mp (hide_match n1).toMatch
      rcases this with ⟨_, h2, _⟩ | ⟨-, h2⟩
      · cases h2
      · exact h2 ⟨c, hc, (inRanges_iff c).mp h1⟩
    · refine absurd ((MatchT.lit (g := visible) (S := S) (X := X) (cps := [47]) (ci := false)
        (i := j) (Γ := Δ)).det n2) ?_
      simp [litStep, litAt, hc]
    · refine absurd ((MatchT.lit (g := visible) (S := S) (X := X) (cps := [62]) (ci := false)
        (i := j) (Γ := Δ)).det n3) ?_
      simp [litStep, litAt, hc]

/-- The names `script` and `style` (sec-raw-text-elements). -/
def rawNames : List (List Nat) := [[115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101]]

/-- `script` and `style` begin with `s` (sec-raw-text-elements). -/
theorem rawNames_s {l : List Nat} (h : l ∈ rawNames) : ∃ r, l = 115 :: r := by
  simp only [rawNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨_, rfl⟩

/-- `script` and `style` are excluded names (sec-elements-syntax). -/
theorem excluded {i j : Nat} {Γ Γ' Δ : Env} {ts : Forest}
    (h : MatchT visible S X (.ref NT.ElementName) i Γ (some (j, Γ', ts)))
    (hj : j ≤ S.size) (hn : slice S i j ∈ rawNames) : ¬ MatchT visible S X (.ref 28) i Δ none := by
  intro h1
  have get : ∀ {n : Nat} {r : Expr}, grammar.rules[n]? = some r → ∀ {i Γ},
      MatchT visible S X (.ref n) i Γ none → MatchT visible S X r i Γ none := by
    intro n r hr i Γ h
    obtain ⟨b, hb, h⟩ := ref_none h
    have hb : grammar.rules[n]? = some b := hb
    rw [hr] at hb; cases hb; exact h
  have h1 := get (n := 28) (r := rule28) (by decide +kernel) h1
  have h1 := get (n := 27) (r := rule27) (by decide +kernel)
    (choice_none (choice_none (choice_none (choice_none (choice_none h1).2).2).2).2).1
  have key : ∀ {e : Expr}, MatchT visible S X (.seq e (.ref 23)) i Δ none →
      ¬ MatchT visible S X e i Δ (some (j, Δ, [])) := by
    intro e h1 h2
    generalize ho : (none : Option (Nat × Env × Forest)) = o at h1
    cases h1 with
    | seqFail h3 => cases h2.det h3
    | @seqOk _ _ _ _ _ _ _ r h3 h4 =>
      cases h2.det h3
      cases r with
      | none => exact name_end h h4
      | some p => cases ho
  have hlen : j = i + (slice S i j).length := by
    have : (slice S i j).length ≠ 0 := by
      obtain ⟨r, hr⟩ := rawNames_s hn; rw [hr]; simp
    rw [slice_length S hj] at this ⊢; omega
  have lit : ∀ {l : List Nat}, slice S i j = l →
      MatchT visible S X (.lit l false) i Δ (some (j, Δ, [])) := by
    intro l hl
    have h2 : litAt S false l i = true := by
      have := items_lit (S := S) (i := i) (j := j) (ts := []) (cps := l) (r := [])
        (by simp [items, hl]) (by show i ≤ j; omega)
      exact this
    have := MatchT.lit (g := visible) (S := S) (X := X) (cps := l) (ci := false) (i := i) (Γ := Δ)
    have h3 : i + l.length = j := by rw [← hl]; omega
    simpa [litStep, h2, h3] using this
  simp only [rawNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  refine key h1 ?_
  rcases hn with hn | hn
  · exact .choiceOk (lit hn)
  · refine .choiceNext ?_ (lit hn)
    have h2 := MatchT.lit (g := visible) (S := S) (X := X) (cps := [115, 99, 114, 105, 112, 116])
      (ci := false) (i := i) (Γ := Δ)
    have h3 := litAt_get (items_lit (S := S) (i := i) (j := j) (ts := []) (r := [])
      (cps := [115, 116, 121, 108, 101])
      (by simp only [items, hn, List.append_nil]) (by show i ≤ j; omega)) 1 (by decide)
    have : litAt S false [115, 99, 114, 105, 112, 116] i = false := by
      cases h4 : litAt S false [115, 99, 114, 105, 112, 116] i with
      | false => rfl
      | true => have := litAt_get h4 1 (by decide); rw [h3] at this; cases this
    simpa [litStep, this] using h2

/-- The name of a regular element (sec-elements-syntax): the only `ElementName` of `named r`, and
    what follows. -/
theorem named_inv {n : Nat} {r : Expr} {i j : Nat}
    {Γ Γ' : Env} {ts : Forest}
    (h : MatchT visible S X (.seq (.capture 0 (.ref n)) r) i Γ (some (j, Γ', ts)))
    (hn : n = NT.ElementName) (hr : noName r = true) :
    ∃ m Γ₁ Γ₂ cs v, MatchT visible S X (.ref NT.ElementName) i Γ (some (m, Γ₁, [.node n i m cs])) ∧
      MatchT visible S X r m Γ₂ (some (j, Γ', v)) ∧ ts = .node n i m cs :: v ∧
      ∀ t ∈ ts, t.label = .nt NT.ElementName → t = .node n i m cs := by
  subst hn
  obtain ⟨m, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
  obtain ⟨Γ₂, h1⟩ := capture_inv h1
  obtain ⟨_, _, cs, _, rfl, _, _⟩ := visible_ref h1
  refine ⟨m, Γ₂, Γ₁, cs, v, h1, h2, rfl, ?_⟩
  intro t ht hl
  rcases List.mem_append.mp ht with ht | ht
  · simpa using ht
  · have := trees_all h2 rfl hr t ht
    simp [hl] at this

/-- **The content of a `script` or `style` element is raw** (sec-raw-text-elements,
    markup.raw-text.content): when the name of a regular element is `script` or `style`, no tree
    follows its start tag. -/
theorem raw_items (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    {b : Expr} (hb : grammar.rules[NT.RegularElement]? = some b) (hi : i ≤ S.size)
    (h : MatchT visible S X b i Γ (some (j, Γ', ts))) {t : PNode} (ht : t ∈ ts)
    (hl : t.label = .nt NT.ElementName) (hn : slice S t.start t.stop ∈ rawNames)
    {p : List Item} {cs : List Item} {q : List Item}
    (he : items S i j ts = p ++ .node NT.StartTag cs :: q) : ∃ l : List Nat, q = l.map .char := by
  have chars : ∀ {r : Expr} {i j : Nat} {Γ Γ' : Env} {ts : Forest}, after noNodes r = true →
      MatchT visible S X r i Γ (some (j, Γ', ts)) → ∀ p cs q,
        items S i j ts = p ++ .node NT.StartTag cs :: q → ∃ l : List Nat, q = l.map .char := by
    intro r i j Γ Γ' ts hs h
    refine after_items hX (Q := fun q => ∃ l : List Nat, q = l.map .char) ?_ hs h
    intro e i j Γ Γ' ts hs h
    have := forest_nil h hs rfl
    subst this
    exact ⟨slice S i j, rfl⟩
  have ha := alts_table
  rw [hb] at ha
  simp only [Option.getD_some] at ha
  have start : ∀ {i m n : Nat} {cs : Forest}, t = .node n i m cs → S[i]? = some 115 := by
    intro i m n cs ht
    obtain ⟨r, hr⟩ := rawNames_s hn
    rw [ht] at hr
    exact (slice_cons hr).1
  have alt : ∀ {e : Expr}, altOk e = true → MatchT visible S X e i Γ (some (j, Γ', ts)) →
      ∃ l : List Nat, q = l.map .char := by
    intro e hs h
    unfold altOk at hs
    split at hs
    · rename_i l n r
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨hn', hr⟩, hs⟩ := hs
      obtain ⟨m, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
      obtain ⟨rfl, rfl, rfl, pl, hl1⟩ := and_inv h1
      obtain ⟨m, Γ₁, u, v, h2', h3, rfl, hi2, -, -⟩ := items_seq hX h2
      obtain ⟨-, rfl, rfl, rfl⟩ := lit_inv h2'
      obtain ⟨m, Γ₂, Γ₃, cs', w, h4, h5, rfl, h6⟩ := named_inv h3 hn' hr
      have h6 := h6 t (by simpa using ht) hl
      rcases hs with hs | hs
      · simp only [List.nil_append] at hi2 he
        rw [hi2, items_of_lit h2'] at he
        have hs' : after noNodes (.seq (.capture 0 (.ref n)) r) = true := by
          have h7 : noTag (.capture 0 (.ref n)) = true := by rw [hn']; decide
          have h8 : ¬ Expr.capture 0 (.ref n) = .ref NT.StartTag := by simp
          simp only [after, h8, ite_false, h7, hs, Bool.and_self]
        cases p with
        | nil => simp at he
        | cons x p =>
          rw [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons_append] at he
          exact chars hs' h3 p cs q (List.cons.inj he).2
      · split at hs
        · rename_i b'
          obtain ⟨pj, pΓ, pt⟩ := pl
          obtain ⟨m', Γ₁, u, v, h7, h8, -⟩ := seq_inv hl1
          obtain ⟨-, rfl, -, -⟩ := lit_inv h7
          obtain ⟨m', Γ₁, u, v, h7, h8, -⟩ := seq_inv h8
          exact absurd (start h6) (headNotS_get hs h7)
        · cases hs
    · rename_i n r
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨m, Γ₁, u, v, h1, h2, rfl⟩ := seq_inv h
      obtain ⟨-, rfl, rfl, rfl⟩ := lit_inv h1
      obtain ⟨m, Γ₁, u, v, h2', h3, rfl⟩ := seq_inv h2
      obtain ⟨rfl, rfl, rfl, h2''⟩ := not_inv h2'
      obtain ⟨m, Γ₂, Γ₃, cs', w, h4, h5, rfl, h6⟩ := named_inv h3 hs.1 hs.2
      have h6 := h6 t (by simpa using ht) hl
      rw [h6] at hn
      have hb1 : _ ≤ S.size := h1.toMatch.bound hX hi rfl
      exact absurd h2'' (excluded h4 (h4.toMatch.bound hX hb1 rfl) hn)
    · cases hs
  clear hb
  revert ha h
  fun_induction altsOk b with
  | case1 a b ih =>
    intro h hs
    rw [Bool.and_eq_true] at hs
    rcases choice_inv h with h | ⟨-, h⟩
    · exact alt hs.1 h
    · exact ih h hs.2
  | case2 e _ => intro h hs; exact alt hs h

/-! ## Attribute values -/

/-- The labels at the top level of an attribute value and of the content of a `textarea` element
    (sec-attribute-values, sec-raw-text-elements): `AttributeValueExpression` only. -/
theorem value_table : [NT.AttributeValue, NT.RegularElementTextareaContent].all (fun n =>
    treesE (fun l => decide (l = .nt NT.AttributeValueExpression))
      ((grammar.rules[n]?).getD .any)) = true := by decide +kernel

/-- A repetition of a class consumes code points (sec-match step 9). -/
theorem plus_lt (hX : ExtSound External.mayBeEmpty S X) {neg : Bool} {rs : List (Nat × Nat)}
    {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    (h : MatchT visible S X (.plus (.cls neg rs)) i Γ (some (j, Γ', ts))) :
    ∃ c, S[i]? = some c ∧ (inRanges c rs != neg) = true ∧ i < j := by
  generalize ho : some (j, Γ', ts) = o at h
  cases h with
  | plus h =>
    subst ho
    obtain ⟨m, Γ₁, u, v, h1, h2, -⟩ := seq_inv h
    obtain ⟨c, hc, hr, rfl, -⟩ := cls_inv h1
    have := (tiled_of_match visible_hidden hX h2 rfl).le
    exact ⟨c, hc, hr, by omega⟩

/-- A value between two quotes (sec-attribute-values). -/
theorem quoted (hX : ExtSound External.mayBeEmpty S X) {q : Nat} {e : Expr} {i j : Nat}
    {Γ Γ' : Env} {ts : Forest}
    (h : MatchT visible S X (.seq (.lit [q] false) (.seq e (.lit [q] false))) i Γ
      (some (j, Γ', ts))) :
    S[i]? = some q ∧ i + 2 ≤ j ∧ Tiled (i + 1) ts (j - 1) ∧
      items S i j ts = .char q :: items S (i + 1) (j - 1) ts ++ [.char q] := by
  obtain ⟨m, Γ₁, u, v, h1, h2, rfl, hi1, -, -⟩ := items_seq hX h
  obtain ⟨hq, rfl, rfl, rfl⟩ := lit_inv h1
  obtain ⟨m, Γ₁, u, v, h2, h3, rfl, hi2, t1, -⟩ := items_seq hX h2
  obtain ⟨-, rfl, rfl, rfl⟩ := lit_inv h3
  have hle := t1.le
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at *
  rw [items_of_lit h1, hi2, items_of_lit h3] at hi1
  refine ⟨?_, by omega, by simpa using t1, by simpa using hi1⟩
  have := litAt_get hq 0 (by simp)
  simpa using this

/-- **The shape of an attribute value** (sec-attributes-syntax, sec-attribute-values): it is not
    empty; it begins with a quote exactly when it is quoted, and then it ends with that quote. -/
theorem value_shape (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    {b : Expr} (hb : grammar.rules[NT.AttributeValue]? = some b)
    (h : MatchT visible S X b i Γ (some (j, Γ', ts))) (q : Nat) (hq : q = 34 ∨ q = 39)
    (hS : S[i]? = some q) :
    i + 2 ≤ j ∧ Tiled (i + 1) ts (j - 1) ∧
      items S i j ts = .char q :: items S (i + 1) (j - 1) ts ++ [.char q] := by
  have hb' : grammar.rules[NT.AttributeValue]? = some rule62 := by decide +kernel
  rw [hb'] at hb; cases hb
  have litHead : ∀ {c : Nat} {r : List Nat} {a : Nat}, litAt S false (c :: r) a = true →
      S[a]? = some c := by
    intro c r a h; simpa using litAt_get h 0 (by simp)
  rcases choice_inv h with h | ⟨-, h⟩
  · obtain ⟨m, Γ₁, u, v, h1, -, -⟩ := seq_inv h
    have := litHead (lit_inv h1).1
    rw [hS] at this; cases this; omega
  rcases choice_inv h with h | ⟨-, h⟩
  · obtain ⟨h1, h2⟩ := quoted hX h
    rw [hS] at h1; cases h1; exact h2
  rcases choice_inv h with h | ⟨-, h⟩
  · obtain ⟨h1, h2⟩ := quoted hX h
    rw [hS] at h1; cases h1; exact h2
  · obtain ⟨m₀, Γ₀, u₀, v₀, h, -, -⟩ := seq_inv h
    generalize ho : some (m₀, Γ₀, u₀) = o at h
    generalize he : Expr.plus _ = e at h
    cases h with
    | plus h =>
      cases he; subst ho
      obtain ⟨m, Γ₁, u, v, h1, h2, -⟩ := seq_inv h
      rcases choice_inv h1 with h1 | ⟨-, h1⟩
      · obtain ⟨b, _, _, hb, -, -, h1⟩ := visible_ref h1
        have hb' : grammar.rules[64]? = some rule64 := by decide +kernel
        rw [hb'] at hb; cases hb
        obtain ⟨m, Γ₁, u, v, h1, -, -⟩ := seq_inv h1
        have := litHead (lit_inv h1).1
        rw [hS] at this; cases this; omega
      · obtain ⟨m, Γ₁, u, v, h1, -, -⟩ := seq_inv h1
        obtain ⟨-, -, -, h1⟩ := not_inv h1
        obtain ⟨b, hb, h1⟩ := ref_none h1
        have hb' : visible.rules[63]? = some rule63 := by
          show grammar.rules[63]? = some rule63
          decide +kernel
        rw [hb'] at hb; cases hb
        obtain ⟨-, h1⟩ := choice_none h1
        generalize ho : (none : Option (Nat × Env × Forest)) = o at h1
        cases h1 with
        | cls =>
          unfold clsStep at ho
          rw [hS] at ho
          rcases hq with rfl | rfl <;> simp [inRanges] at ho
    | _ => cases he

/-- The nonterminals that may match the empty sequence are among those of the certificate
    (sec-grammar-notation-well-formedness condition 3). -/
theorem nullable_table : (List.range grammar.rules.size).all (fun n =>
    !nullableB External.mayBeEmpty certificate.nullable ((grammar.rules[n]?).getD .any) ||
      certificate.nullable.contains n) = true := by decide +kernel

/-- An attribute value and the value of a static attribute are not empty (sec-attributes-syntax,
    sec-script-element). -/
theorem value_lt (hX : ExtSound External.mayBeEmpty S X) {n i j : Nat} {Γ Γ' : Env} {ts : Forest}
    {b : Expr} (hn : n = NT.AttributeValue ∨ n = NT.ComponentStaticAttributeValue)
    (hb : grammar.rules[n]? = some b)
    (h : MatchT visible S X b i Γ (some (j, Γ', ts))) : i < j := by
  have hle := (tiled_of_match visible_hidden hX h rfl).le
  rcases Nat.eq_or_lt_of_le hle with rfl | h1
  · exfalso
    have h1 := (hide_match h).toMatch.nullable hX (Γ' := Γ') rfl
    have h2 := nullableB_sound (N := certificate.nullable) (by
      intro n b hb hs
      have := List.all_eq_true.mp nullable_table n (List.mem_range.mpr (lt_of_getElem? hb))
      simpa [hb, hs] using this) h1
    have h3 : ∀ n, n = NT.AttributeValue ∨ n = NT.ComponentStaticAttributeValue →
        nullableB External.mayBeEmpty certificate.nullable ((grammar.rules[n]?).getD .any) = false
          := by
      rintro n (rfl | rfl) <;> decide +kernel
    have := h3 n hn
    simp only [hb, Option.getD_some, h2] at this
    cases this
  · exact h1

/-! ## Await blocks and transitions -/

/-- **The rest of an await block begins with `then`, `catch` or `}`** (sec-await-block-syntax). -/
theorem await_items (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    {b : Expr} (hb : grammar.rules[NT.AwaitBlockRest]? = some b)
    (h : MatchT visible S X b i Γ (some (j, Γ', ts))) :
    ∃ l ∈ [[116, 104, 101, 110], [99, 97, 116, 99, 104], [125]], ∃ r,
      items S i j ts = l.map .char ++ r := by
  have hb' : grammar.rules[NT.AwaitBlockRest]? = some rule80 := by decide +kernel
  rw [hb'] at hb; cases hb
  have key : ∀ {l : List Nat} {e : Expr},
      MatchT visible S X (.seq (.lit l false) e) i Γ (some (j, Γ', ts)) →
        ∃ r, items S i j ts = l.map .char ++ r := by
    intro l e h
    obtain ⟨m, Γ₁, u, v, h1, h2, rfl, hi1, -, -⟩ := items_seq hX h
    exact ⟨_, by rw [hi1, items_of_lit h1]⟩
  rcases choice_inv h with h | ⟨-, h⟩
  · exact ⟨_, by simp, key h⟩
  rcases choice_inv h with h | ⟨-, h⟩
  · exact ⟨_, by simp, key h⟩
  · exact ⟨_, by simp, key h⟩

/-- **A transition directive begins with its kind** (sec-transition-directive-syntax), one of
    `transition`, `in` and `out`. -/
theorem kind_text (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ Γ' : Env} {ts : Forest}
    {b : Expr} (hb : grammar.rules[NT.TransitionDirective]? = some b)
    (h : MatchT visible S X b i Γ (some (j, Γ', ts))) :
    ∃ a cs r, items S i j ts = .node NT.TransitionDirectiveKind cs :: r ∧
      textL cs = slice S i a ∧ i ≤ a ∧ slice S i a ∈
        [[116, 114, 97, 110, 115, 105, 116, 105, 111, 110], [105, 110], [111, 117, 116]] := by
  have hb' : grammar.rules[NT.TransitionDirective]? = some rule96 := by decide +kernel
  rw [hb'] at hb; cases hb
  obtain ⟨m, Γ₁, u, v, h1, h2, rfl, hi1, t1, -⟩ := items_seq hX h
  obtain ⟨b, Δ, cs, hb, rfl, -, h3⟩ := visible_ref h1
  have hb' : grammar.rules[97]? = some rule97 := by decide +kernel
  rw [hb'] at hb; cases hb
  have hs := solid_text hX h3 rfl (by decide)
  rw [items_node] at hi1
  refine ⟨m, items S i m cs, _, hi1, hs, t1.le, ?_⟩
  have key : ∀ {l : List Nat} , MatchT visible S X (.lit l false) i Γ (some (m, Δ, cs)) →
      slice S i m = l := by
    intro l h
    obtain ⟨h4, rfl, -, -⟩ := lit_inv h
    exact litAt_slice h4
  rcases choice_inv h3 with h | ⟨-, h⟩
  · simp [key h]
  rcases choice_inv h with h | ⟨-, h⟩
  · simp [key h]
  · simp [key h]

end

end SvelteSyntax.Pkg00Front03
