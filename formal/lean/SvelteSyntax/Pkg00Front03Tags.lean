/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: what the construction reads in the source
  text after a start tag, in the rest of an await block and in the parameters of a snippet is the
  same for two source texts with the same skeleton (notation.ws.in-tags, notation.ws.optional).
-/
import SvelteSyntax.Pkg00Front03Items

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

/-! ## Start tags -/

/-- A tree in the middle of a tiled forest (sec-grammar-notation-goal). -/
theorem Tiled.split {v : PNode} {w : Forest} {j : Nat} : ∀ {u : Forest} {i : Nat},
    Tiled i (u ++ v :: w) j → Tiled i u v.start ∧ v.start ≤ v.stop ∧ Tiled v.stop w j
  | [], _, h => ⟨h.1, h.2.1, h.2.2⟩
  | _ :: _, _, h => by
    obtain ⟨h1, h2, h3⟩ := Tiled.split h.2.2
    exact ⟨⟨h.1, h.2.1, h1⟩, h2, h3⟩

/-- The items around a tree (sec-grammar-notation-goal). -/
theorem items_split (S : Array Nat) {i j : Nat} {u : Forest} {v : PNode} {w : Forest}
    (h : Tiled i (u ++ v :: w) j) :
    items S i j (u ++ v :: w) = items S i v.start u ++ itemT S v :: items S v.stop j w := by
  obtain ⟨h1, h2, h3⟩ := h.split
  rw [items_append S h1 (show Tiled v.start (v :: w) j from ⟨Nat.le_refl _, h2, h3⟩)]
  simp [items, slice, List.extract_eq_take_drop]

/-- The first child with a label comes from the first tree with that label
    (sec-grammar-notation-goal). -/
theorem pick_split {n : Nat} (hn : ¬ (n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace)) :
    ∀ {c : Forest} {r}, pick? [.nt n] ((c.filter (!isRun ·)).map hid) = some r →
      ∃ u v w, c = u ++ v :: w ∧ r.1 = hid v ∧ v.label = .nt n ∧ ∀ t ∈ u, t.label ≠ .nt n
  | [], _, h => by cases h
  | t :: c, r, h => by
    have hl : (hid t).label = t.label := by cases t <;> rfl
    by_cases hr : isRun t = true
    · have h' : ∃ r', pick? [.nt n] ((c.filter (!isRun ·)).map hid) = some r' ∧ r'.1 = r.1 := by
        have e : (t :: c).filter (!isRun ·) = c.filter (!isRun ·) := by simp [hr]
        revert r
        rw [e]
        exact fun r h => ⟨r, h, rfl⟩
      obtain ⟨r', h1, h2⟩ := h'
      obtain ⟨u, v, w, rfl, h3, h4, h5⟩ := pick_split hn h1
      refine ⟨t :: u, v, w, rfl, h2 ▸ h3, h4, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · intro h6
        cases x with
        | node m a b cs =>
          simp only [PNode.label, Label.nt.injEq] at h6
          subst h6
          exact hn (by simpa [isRun] using hr)
        | ext => cases h6
      · exact h5 x hx
    · have e : ((t :: c).filter (!isRun ·)).map hid = hid t :: (c.filter (!isRun ·)).map hid := by
        simp [hr]
      revert r
      rw [e]
      intro r h
      unfold pick? at h
      split at h
      · rename_i hc
        cases h
        refine ⟨[], t, c, rfl, rfl, ?_, by simp⟩
        rw [hl] at hc; simpa using hc
      · rename_i hc
        obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨u, v, w, rfl, h3, h4, h5⟩ := pick_split hn h1
        refine ⟨t :: u, v, w, rfl, by rw [← h2]; exact h3, h4, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hl] at hc; simpa using hc
        · exact h5 x hx

/-- The items before and after the first node of a nonterminal are determined
    (sec-grammar-notation-goal). -/
theorem split_node {n : Nat} : ∀ {p₁ p₂ q₁ q₂ : List Item} {a b : List Item},
    (∀ cs, Item.node n cs ∉ p₁) → (∀ cs, Item.node n cs ∉ p₂) →
      p₁ ++ .node n a :: q₁ = p₂ ++ .node n b :: q₂ → q₁ = q₂
  | [], [], _, _, _, _, _, _, h => by cases h; rfl
  | [], x :: p₂, _, _, a, _, _, h₂, h => by
    cases h; exact absurd (.head _) (h₂ a)
  | x :: p₁, [], _, _, _, b, h₁, _, h => by
    cases h; exact absurd (.head _) (h₁ b)
  | x :: p₁, y :: p₂, _, _, _, _, h₁, h₂, h =>
    split_node (p₁ := p₁) (p₂ := p₂) (fun cs hm => h₁ cs (.tail _ hm))
      (fun cs hm => h₂ cs (.tail _ hm)) (List.cons.inj h).2

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- The nonterminals with a start tag (sec-elements-syntax, sec-svelte-options-syntax). -/
def tagNts : List Nat := [NT.SvelteOptionsElement, NT.RegularElement, NT.RegularElementOmittedEnd,
  NT.ComponentElement, NT.SpecialElementTag]

/-- **After the start tags of corresponding elements** (sec-elements-syntax,
    sec-self-closing-tags): the items are the same, and begin with `>` or `/>`. -/
theorem tag_rel (E : Inputs C₁ X₁ C₂ X₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : N C₁.S X₁ C₂.S X₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hn : n ∈ tagNts) {r₁ r₂}
    (h₁ : pick? [.nt NT.StartTag] (hideL c₁) = some r₁)
    (h₂ : pick? [.nt NT.StartTag] (hideL c₂) = some r₂) :
    ∃ w₁ w₂ p₁ a₁, items C₁.S r₁.1.stop j₁ w₁ = items C₂.S r₂.1.stop j₂ w₂ ∧
      Tiled r₁.1.stop w₁ j₁ ∧ Tiled r₂.1.stop w₂ j₂ ∧ Gt (items C₁.S r₁.1.stop j₁ w₁) ∧
      items C₁.S i₁ j₁ c₁ = p₁ ++ .node NT.StartTag a₁ :: items C₁.S r₁.1.stop j₁ w₁ := by
  have hns : ¬ (NT.StartTag = NT.OptionalWhiteSpace ∨ NT.StartTag = NT.RequiredWhiteSpace) := by
    decide
  revert r₁ r₂
  rw [hideL_filter h.d₁.2, hideL_filter h.d₂.2]
  intro r₁ r₂ h₁ h₂
  obtain ⟨u₁, v₁, w₁, rfl, e₁, l₁, f₁⟩ := pick_split hns h₁
  obtain ⟨u₂, v₂, w₂, rfl, e₂, l₂, f₂⟩ := pick_split hns h₂
  obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, -⟩, hi⟩ := h
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  have s1 := items_split C₁.S t1
  have s2 := items_split C₂.S t2
  have node : ∀ (S : Array Nat) {v : PNode}, v.label = .nt NT.StartTag →
      ∃ a, itemT S v = .node NT.StartTag a := by
    intro S v hv
    cases v with
    | node m a b cs =>
      have : m = NT.StartTag := by simpa [PNode.label] using hv
      subst this
      exact ⟨items S a b cs, by simp only [itemT, hns, ite_false]⟩
    | ext => cases hv
  obtain ⟨a₁, g₁⟩ := node C₁.S l₁
  obtain ⟨a₂, g₂⟩ := node C₂.S l₂
  rw [g₁] at s1
  rw [g₂] at s2
  have none₁ : ∀ cs, Item.node NT.StartTag cs ∉ items C₁.S i₁ v₁.start u₁ := by
    intro cs hm; obtain ⟨t, ht, hl⟩ := items_mem hm; exact f₁ t ht hl
  have none₂ : ∀ cs, Item.node NT.StartTag cs ∉ items C₂.S i₂ v₂.start u₂ := by
    intro cs hm; obtain ⟨t, ht, hl⟩ := items_mem hm; exact f₂ t ht hl
  have hq := split_node none₁ none₂ (s1 ▸ s2 ▸ hi)
  have p₁ : r₁.1.stop = v₁.stop := by rw [e₁]; cases v₁ <;> rfl
  have p₂ : r₂.1.stop = v₂.stop := by rw [e₂]; cases v₂ <;> rfl
  rw [p₁, p₂]
  have ha := List.all_eq_true.mp after_table n (by simpa [tagNts] using hn)
  rw [hb] at ha
  exact ⟨w₁, w₂, _, _, hq, t1.split.2.2, t2.split.2.2,
    after_items E.ext₁ (Q := Gt) (gt_items E.ext₁) ha m1 _ _ _ s1, s1⟩

/-- Whether the text after the start tag is `/>` is in the skeleton (sec-self-closing-tags). -/
theorem selfClosing_rel (E : Inputs C₁ X₁ C₂ X₂) {n i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : N C₁.S X₁ C₂.S X₂ n i₁ j₁ c₁ i₂ j₂ c₂) (hn : n ∈ tagNts) {r₁ r₂}
    (h₁ : pick? [.nt NT.StartTag] (hideL c₁) = some r₁)
    (h₂ : pick? [.nt NT.StartTag] (hideL c₂) = some r₂) :
    C₁.startsWith r₁.1.stop "/>" = C₂.startsWith r₂.1.stop "/>" := by
  obtain ⟨w₁, w₂, p₁, a₁, hq, t1, t2, hg, -⟩ := tag_rel E h hn h₁ h₂
  have e : stringToCps "/>" = [47, 62] := by decide
  show litAt C₁.S false _ _ = litAt C₂.S false _ _
  rw [e]
  rcases hg with ⟨r, hr⟩ | ⟨r, hr⟩
  · have g1 := (items_uncons hr t1).1
    have g2 := (items_uncons (hq ▸ hr) t2).1
    simp [litAt, g1, g2]
  · rw [items_lit (cps := [47, 62]) (r := r) (by simpa using hr) t1,
      items_lit (cps := [47, 62]) (r := r) (by simpa using hq ▸ hr) t2]

/-- `pick` is `pick?` (sec-grammar-notation-abstract-syntax). -/
theorem pick_eq (ls : List Label) : ∀ {cs : Forest} (h : hasLabel ls cs = true),
    pick? ls cs = some (pick ls cs h)
  | [], h => absurd h (by simp [hasLabel])
  | c :: cs, h => by
    unfold pick? pick
    by_cases hc : ls.contains c.label = true
    · rw [dite_eq_left hc, dite_eq_left hc]
    · rw [dite_eq_right hc, dite_eq_right hc, pick_eq ls]; rfl

/-! ## Names and raw text -/

/-- A string of characters that code points have (sec-source-text-encoding) comes from those code
    points only. -/
theorem cpsToString_inv {l : List Nat} {s : String} (h : cpsToString l = s)
    (hs : '�' ∉ s.toList) : l = s.toList.map Char.toNat := by
  subst h
  simp only [cpsToString, String.toList_ofList, List.mem_map, not_exists, not_and] at hs ⊢
  rw [List.map_map]
  conv => lhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro c hc
  have := hs c hc
  simp only [Function.comp, id]
  split
  · rfl
  · rename_i hv; exact absurd (dite_eq_right hv) this

/-- **The content of a `script` or `style` element is in the skeleton** (sec-raw-text-elements). -/
theorem raw_rel (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : N C₁.S X₁ C₂.S X₂ NT.RegularElement i₁ j₁ c₁ i₂ j₂ c₂) {r₁ r₂ : _} {m₁ : _}
    (h₁ : pick? [.nt NT.StartTag] (hideL c₁) = some r₁)
    (h₂ : pick? [.nt NT.StartTag] (hideL c₂) = some r₂)
    (hm : pick? [.nt NT.ElementName] (hideL c₁) = some m₁)
    (hn : C₁.textOf m₁.1 = "script" ∨ C₁.textOf m₁.1 = "style") (k : Nat) :
    C₁.str (r₁.1.stop + 1) (j₁ - k) = C₂.str (r₂.1.stop + 1) (j₂ - k) := by
  obtain ⟨w₁, w₂, p₁, a₁, hq, t1, t2, -, hs⟩ := tag_rel E h (by decide) h₁ h₂
  have hns : ¬ (NT.ElementName = NT.OptionalWhiteSpace ∨ NT.ElementName = NT.RequiredWhiteSpace) := by
    decide
  have hm' : ∃ t ∈ c₁, t.label = .nt NT.ElementName ∧ slice C₁.S t.start t.stop ∈ rawNames := by
    revert m₁
    rw [hideL_filter h.d₁.2]
    intro m₁ hm hn
    obtain ⟨u, v, w, rfl, e, l, -⟩ := pick_split hns hm
    refine ⟨v, by simp, l, ?_⟩
    have e' : C₁.textOf m₁.1 = cpsToString (slice C₁.S v.start v.stop) := by
      rw [e]; cases v <;> rfl
    rw [e'] at hn
    rcases hn with hn | hn
    · rw [cpsToString_inv hn (by decide)]; decide
    · rw [cpsToString_inv hn (by decide)]; decide
  obtain ⟨t, ht, hl, hr⟩ := hm'
  obtain ⟨⟨⟨-, z1, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨-, z2, -⟩, -⟩, hi⟩ := h
  have hle : i₁ ≤ C₁.S.size := Nat.le_trans (tiled_of_match visible_hidden E.ext₁ m1 rfl).le z1
  obtain ⟨l, hl⟩ := raw_items E.ext₁ hb hle m1 ht hl hr hs
  have e1 := (items_chars hl).2
  have e2 := (items_chars (hq ▸ hl)).2
  have := T.part (t₁ := .ext .program r₁.1.stop j₁) (t₂ := .ext .program r₂.1.stop j₂)
    (C₁ := C₁) (C₂ := C₂) ⟨e1.trans e2.symm, t1.le, t2.le, z1, z2⟩ 1 k
  exact congrArg cpsToString this

/-! ## Await blocks -/

/-- Which alternative of `AwaitBlockRest` matched is in the skeleton (sec-await-block-syntax). -/
theorem await_rel (E : Inputs C₁ X₁ C₂ X₂) {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest}
    (h : N C₁.S X₁ C₂.S X₂ NT.AwaitBlockRest i₁ j₁ c₁ i₂ j₂ c₂) :
    C₁.startsWith i₁ "then" = C₂.startsWith i₂ "then" ∧
      C₁.startsWith i₁ "catch" = C₂.startsWith i₂ "catch" := by
  obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, m1⟩, -⟩, ⟨⟨-, -, b', Γ', Δ', hb', m2⟩, -⟩, hi⟩ := h
  have t1 := tiled_of_match visible_hidden E.ext₁ m1 rfl
  have t2 := tiled_of_match visible_hidden E.ext₂ m2 rfl
  obtain ⟨l, hl, r, hr⟩ := await_items E.ext₁ hb m1
  have g1 := items_lit hr t1
  have g2 := items_lit (hi ▸ hr) t2
  have c1 : stringToCps "then" = [116, 104, 101, 110] := by decide
  have c2 : stringToCps "catch" = [99, 97, 116, 99, 104] := by decide
  show litAt C₁.S false _ _ = litAt C₂.S false _ _ ∧ litAt C₁.S false _ _ = litAt C₂.S false _ _
  rw [c1, c2]
  have hd : ∀ {S : Array Nat} {i c : Nat} {r : List Nat}, litAt S false (c :: r) i = true →
      S[i]? = some c := by
    intro S i c r h; simpa using litAt_get h 0 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · rw [g1, g2]; simp [litAt, hd g1, hd g2]
  · rw [g1, g2]; simp [litAt, hd g1, hd g2]
  · simp [litAt, hd g1, hd g2]

/-! ## Parameters of a snippet -/

/-- Bracket matching moves forward (sec-bracket-matching). -/
theorem scan_ge {S : Array Nat} : ∀ {f k : Nat} {stk : List BracketFrame} {p : Nat},
    bracketScan S f k stk = .close p → k ≤ p := by
  intro f
  induction f with
  | zero => intro k stk p h; simp [bracketScan] at h
  | succ f ih =>
    intro k stk p h
    have next : ∀ {k' stk'}, k < k' → bracketScan S f k' stk' = .close p → k ≤ p :=
      fun h1 h2 => Nat.le_trans (Nat.le_of_lt h1) (ih h2)
    cases stk with
    | nil => simp only [bracketScan, BracketResult.close.injEq] at h; omega
    | cons top rest =>
      simp only [bracketScan] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | exact next (by omega) h
        | exact Nat.le_of_eq (BracketResult.close.inj h)

/-- **Bracket matching reads only the text up to the bracket that it finds** (sec-bracket-matching):
    the same text gives the same bracket. -/
theorem scan_rel {S₁ S₂ : Array Nat} {a₁ a₂ d : Nat}
    (hS : ∀ m, m < d → S₁[a₁ + m]? = S₂[a₂ + m]?) :
    ∀ {f m : Nat} {stk : List BracketFrame} {p : Nat},
      bracketScan S₁ f (a₁ + (m + 1)) stk = .close p → p < a₁ + d → ∀ f', p - (a₁ + m) ≤ f' →
      ∃ q, p = a₁ + q ∧ bracketScan S₂ f' (a₂ + (m + 1)) stk = .close (a₂ + q) := by
  intro f
  induction f with
  | zero => intro m stk p h; simp [bracketScan] at h
  | succ f ih =>
    intro m stk p h hp f' hf
    have hge := scan_ge h
    obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hc := hS (m + 1) (by omega)
    have hc' : S₁[a₁ + (m + 1) - 1]? = S₂[a₂ + (m + 1) - 1]? := hS m (by omega)
    have pos₁ : (a₁ + (m + 1) > 0) = True := eq_true (by omega)
    have pos₂ : (a₂ + (m + 1) > 0) = True := eq_true (by omega)
    have one : ∀ {stk'}, bracketScan S₁ f (a₁ + (m + 1) + 1) stk' = .close p →
        ∃ q, p = a₁ + q ∧ bracketScan S₂ f' (a₂ + (m + 1) + 1) stk' = .close (a₂ + q) := by
      intro stk' h
      have := scan_ge h
      exact ih h hp f' (by omega)
    have two : ∀ {stk'}, bracketScan S₁ f (a₁ + (m + 1) + 2) stk' = .close p →
        ∃ q, p = a₁ + q ∧ bracketScan S₂ f' (a₂ + (m + 1) + 2) stk' = .close (a₂ + q) := by
      intro stk' h
      have := scan_ge h
      exact ih (m := m + 2) h hp f' (by omega)
    have here : BracketResult.close (a₁ + (m + 1)) = .close p →
        ∃ q, p = a₁ + q ∧ BracketResult.close (a₂ + (m + 1)) = .close (a₂ + q) := by
      intro h; rw [BracketResult.close.injEq] at h; exact ⟨m + 1, h.symm, rfl⟩
    cases stk with
    | nil => simpa only [bracketScan] using here (by simpa only [bracketScan] using h)
    | cons top rest =>
      have close : (if rest.isEmpty then BracketResult.close (a₁ + (m + 1))
            else bracketScan S₁ f (a₁ + (m + 1) + 1) rest) = .close p →
          ∃ q, p = a₁ + q ∧ (if rest.isEmpty then BracketResult.close (a₂ + (m + 1))
            else bracketScan S₂ f' (a₂ + (m + 1) + 1) rest) = .close (a₂ + q) := by
        intro h
        cases rest with
        | nil => exact here h
        | cons x rest => exact one h
      simp only [bracketScan, ← hc, ← hc', pos₁, pos₂] at h ⊢
      cases hg : S₁[a₁ + (m + 1)]? with
      | none => rw [hg] at h; cases top <;> cases h
      | some c =>
        rw [hg] at h
        cases top with
        | quote q =>
          dsimp only at h ⊢
          by_cases h1 : (c == 92) = true
          · simp only [h1, ite_true] at h ⊢; exact two h
          by_cases h2 : (c == q) = true
          · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at h ⊢; exact one h
          · simp only [h1, h2, ite_false, Bool.false_eq_true] at h ⊢; exact one h
        | template =>
          dsimp only at h ⊢
          by_cases h1 : (c == 92) = true
          · simp only [h1, ite_true] at h ⊢; exact two h
          by_cases h2 : (c == 96) = true
          · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at h ⊢; exact one h
          simp only [h1, h2, ite_false, Bool.false_eq_true] at h ⊢
          have hn : a₁ + (m + 1) + 1 ≤ p := by
            split at h
            · exact Nat.le_trans (by omega) (scan_ge h)
            · exact scan_ge h
          have hd : S₁[a₁ + (m + 1) + 1]? = S₂[a₂ + (m + 1) + 1]? := hS (m + 2) (by omega)
          rw [← hd]
          by_cases h3 : (c == 36 && S₁[a₁ + (m + 1) + 1]? == some 123) = true
          · simp only [h3, ite_true] at h ⊢; exact two h
          · simp only [h3, ite_false, Bool.false_eq_true] at h ⊢; exact one h
        | bracket o =>
          dsimp only at h ⊢
          by_cases h1 : (c == 34 || c == 39) = true
          · simp only [h1, ite_true] at h ⊢; exact one h
          by_cases h2 : (c == 96) = true
          · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at h ⊢; exact one h
          by_cases h3 : (c == 123 || c == 40 || c == 91) = true
          · simp only [h1, h2, h3, ite_true, ite_false, Bool.false_eq_true] at h ⊢; exact one h
          by_cases h4 : (c == 125 || c == 41 || c == 93) = true
          · simp only [h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true] at h ⊢
            by_cases h5 : (c == closingOf o) = true
            · simp only [h5, ite_true] at h ⊢; exact close h
            · simp only [h5, ite_false, Bool.false_eq_true] at h; cases h
          · simp only [h1, h2, h3, h4, ite_false, Bool.false_eq_true] at h ⊢; exact one h
        | angle =>
          dsimp only at h ⊢
          by_cases h1 : (c == 34 || c == 39) = true
          · simp only [h1, ite_true] at h ⊢; exact one h
          by_cases h2 : (c == 96) = true
          · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at h ⊢; exact one h
          by_cases h3 : (c == 60) = true
          · simp only [h1, h2, h3, ite_true, ite_false, Bool.false_eq_true] at h ⊢; exact one h
          simp only [h1, h2, h3, ite_false, Bool.false_eq_true] at h ⊢
          split
          · rename_i h4; rw [ite_eq_left h4] at h; exact close h
          · rename_i h4; rw [ite_eq_right h4] at h; exact one h

/-- The text after white space (sec-white-space), up to the end of a range. -/
theorem skipWs_slice (C : Ctx) {c b : Nat} (h1 : c ≤ b) (h2 : b ≤ C.S.size) :
    slice C.S (C.skipWs c) b = (slice C.S c b).dropWhile isWs := by
  have hl := slice_length C.S (i := c) h2
  have hle := (List.takeWhile_prefix isWs (l := slice C.S c b)).length_le
  have e : C.skipWs c = c + ((slice C.S c b ++ slice C.S b C.S.size).takeWhile isWs).length := by
    rw [← slice_append C.S h1 h2]; rfl
  rw [e, List.takeWhile_append, ← drop_takeWhile]
  split
  · rename_i h3
    rw [h3, List.length_append, hl, List.drop_of_length_le (by omega)]
    apply List.ext_getElem?; intro k; rw [slice_get, ite_eq_right (by omega)]; rfl
  · have := slice_part C.S (i := c) (j := b) (a := ((slice C.S c b).takeWhile isWs).length)
      (b := b - c) (by omega)
    rw [show c + (b - c) = b by omega, List.take_of_length_le (by omega)] at this
    exact this

/-- The type parameters and the parameter list of a snippet (sec-snippet-block-syntax), from the
    match of `@SnippetParameters`: the part of `block`. -/
def paramsOf (C : Ctx) (p : PNode) : Option String × Js :=
  let a := p.start
  let b := p.stop
  let tp : Option String × Nat :=
    if C.at? a == some 60 then
      let close := angleClose C.S a
      (some (C.str (a + 1) close), C.skipWs (close + 1))
    else (none, a)
  (tp.1, C.js .parameters tp.2 b)

/-- **The type parameters and the parameters of a snippet are the same up to positions**
    (sec-snippet-block-syntax, sec-externalsnippetparameters). -/
theorem params_rel (E : Inputs C₁ X₁ C₂ X₂) {a₁ b₁ a₂ b₂ : Nat}
    (h₁ : X₁ .snippetParameters a₁ = some b₁) (h₂ : X₂ .snippetParameters a₂ = some b₂)
    (h : slice C₁.S a₁ b₁ = slice C₂.S a₂ b₂) :
    (paramsOf C₁ (.ext .snippetParameters a₁ b₁)).1 =
        (paramsOf C₂ (.ext .snippetParameters a₂ b₂)).1 ∧
      eJs (paramsOf C₁ (.ext .snippetParameters a₁ b₁)).2 =
        eJs (paramsOf C₂ (.ext .snippetParameters a₂ b₂)).2 := by
  have k₁ := E.ext₁ _ _ _ h₁
  have k₂ := E.ext₂ _ _ _ h₂
  have l₁ : a₁ < b₁ := by
    rcases Nat.eq_or_lt_of_le k₁.1 with h | h
    · exact absurd (k₁.2.2 h.symm) (by decide)
    · exact h
  have hl := len_eq h k₁.2.1 k₂.2.1
  have hS : ∀ m, m < b₁ - a₁ → C₁.S[a₁ + m]? = C₂.S[a₂ + m]? := by
    intro m hm
    have g1 := slice_get C₁.S a₁ b₁ m
    have g2 := slice_get C₂.S a₂ b₂ m
    rw [ite_eq_left (by omega)] at g1 g2
    rw [← g1, ← g2, h]
  have h0 : C₁.S[a₁]? = C₂.S[a₂]? := hS 0 (by omega)
  have p1 : ∀ x y, x ≤ b₁ - a₁ → y ≤ b₁ - a₁ →
      slice C₁.S (a₁ + x) (a₁ + y) = slice C₂.S (a₂ + x) (a₂ + y) := by
    intro x y hx hy
    rw [slice_part C₁.S (j := b₁) (by omega), slice_part C₂.S (j := b₂) (by omega), h]
  by_cases hc : C₁.S[a₁]? = some 60
  · have c₁ := E.snippet₁ _ _ h₁ hc
    have hc2 := h0 ▸ hc
    have key : ∃ q, angleClose C₁.S a₁ = a₁ + q ∧ angleClose C₂.S a₂ = a₂ + q ∧ 1 ≤ q := by
      unfold angleClose at c₁ ⊢
      cases hs : bracketScan C₁.S (C₁.S.size + 1) (a₁ + 1) [.angle] with
      | fail => rw [hs] at c₁; exact absurd c₁ (by simp only; omega)
      | close p =>
        rw [hs] at c₁
        obtain ⟨q, rfl, hq⟩ := scan_rel (m := 0) hS hs (by simp only at c₁; omega) (C₂.S.size + 1)
          (by simp only at c₁; omega)
        have := scan_ge hs
        rw [hq]
        exact ⟨q, rfl, rfl, by omega⟩
    obtain ⟨q, e1, e2, hq⟩ := key
    rw [e1] at c₁
    have s1 : slice C₁.S (a₁ + 1) (a₁ + q) = slice C₂.S (a₂ + 1) (a₂ + q) :=
      p1 1 q (by omega) (by omega)
    have s2 : slice C₁.S (a₁ + q + 1) b₁ = slice C₂.S (a₂ + q + 1) b₂ := by
      have := p1 (q + 1) (b₁ - a₁) (by omega) (by omega)
      rw [show a₁ + (b₁ - a₁) = b₁ by omega, show a₂ + (b₁ - a₁) = b₂ by omega] at this
      exact this
    have s3 : slice C₁.S (C₁.skipWs (a₁ + q + 1)) b₁ = slice C₂.S (C₂.skipWs (a₂ + q + 1)) b₂ := by
      rw [skipWs_slice C₁ (by omega) k₁.2.1, skipWs_slice C₂ (by omega) k₂.2.1, s2]
    have b1 : (C₁.at? a₁ == some 60) = true := by simp [Ctx.at?, hc]
    have b2 : (C₂.at? a₂ == some 60) = true := by simp [Ctx.at?, hc2]
    simp only [paramsOf, PNode.start, PNode.stop, b1, b2, ite_true, e1, e2, eJs, Ctx.js]
    exact ⟨congrArg (fun l => some (cpsToString l)) s1,
      by rw [show C₁.str _ b₁ = C₂.str _ b₂ from congrArg cpsToString s3]⟩
  · have b1 : (C₁.at? a₁ == some 60) = false := by simpa [Ctx.at?] using hc
    have b2 : (C₂.at? a₂ == some 60) = false := by simpa [Ctx.at?, ← h0] using hc
    simp only [paramsOf, PNode.start, PNode.stop, b1, b2, ite_false, Bool.false_eq_true, eJs, Ctx.js,
      true_and]
    rw [show C₁.str a₁ b₁ = C₂.str a₂ b₂ from congrArg cpsToString h]

end

end SvelteSyntax.Pkg00Front03
