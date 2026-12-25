/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the parse trees of two source texts with the
  same skeleton (notation.ws.optional, notation.tests.whitespace-insignificant). The children that
  the construction of the abstract syntax reads (`SvelteSyntax/Build.lean`) correspond to each
  other, with the same labels and the same texts.
-/
import SvelteSyntax.Pkg00Front03Facts
import SvelteSyntax.Pkg00Front03Erase

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build

/-! ## Trees of matches -/

mutual
/-- Every node of a tree is a match of its production (sec-grammar-notation-goal), within the
    text. -/
def DerT (S : Array Nat) (X : Ext) : PNode → Prop
  | .node n i j cs => (i ≤ j ∧ j ≤ S.size ∧ ∃ b Γ Δ, grammar.rules[n]? = some b ∧
      MatchT visible S X b i Γ (some (j, Δ, cs))) ∧ DerL S X cs
  | .ext x i j => X x i = some j
/-- `DerT` for a forest (sec-grammar-notation-goal). -/
def DerL (S : Array Nat) (X : Ext) : Forest → Prop
  | [] => True
  | t :: ts => DerT S X t ∧ DerL S X ts
end

/-- The trees of two parts (sec-match step 7). -/
theorem DerL.append {S : Array Nat} {X : Ext} : ∀ {a b : Forest}, DerL S X a → DerL S X b →
    DerL S X (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, DerL.append h.2 h'⟩

/-- A tree of a forest (sec-grammar-notation-goal). -/
theorem DerL.mem {S : Array Nat} {X : Ext} : ∀ {ts : Forest}, DerL S X ts → ∀ t ∈ ts, DerT S X t
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ h' => DerL.mem h.2 _ h'

/-- **The nodes of a parse tree are matches of their productions** (sec-grammar-notation-goal). -/
theorem der_of_match {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {e : Expr}
    {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    i ≤ S.size → ∀ {j Γ' ts}, r = some (j, Γ', ts) → DerL S X ts := by
  induction h with
  | lit | cls | any | backref =>
    intro _ j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr; cases h; trivial
  | ext =>
    intro _ j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, hk, h⟩ := hr; cases h; exact ⟨hk, trivial⟩
  | @ref n b i Γ r hb hm ih =>
    intro hi j Γ' ts hr
    cases r with
    | none => cases hr
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at hr
      cases hr
      exact ⟨⟨⟨(tiled_of_match visible_hidden hX hm rfl).le, hm.toMatch.bound hX hi rfl, b, Γ, _,
        hb, hm⟩, ih hi rfl⟩, trivial⟩
  | @capture x e i Γ r _ ih =>
    intro hi j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact ih hi rfl
  | seqFail => intro _ _ _ _ hr; cases hr
  | @seqOk _ _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro hi j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact (ih₁ hi rfl).append (ih₂ (h1.toMatch.bound hX hi rfl) rfl)
  | choiceOk _ ih => exact ih
  | choiceNext _ _ _ ih₂ => exact ih₂
  | optOk _ ih => exact ih
  | optNone => intro _ _ _ _ hr; cases hr; trivial
  | starDone => intro _ _ _ _ hr; cases hr; trivial
  | @starStep _ _ _ _ _ _ r h1 h2 ih₁ ih₂ =>
    intro hi j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; exact (ih₁ hi rfl).append (ih₂ (h1.toMatch.bound hX hi rfl) rfl)
  | plus _ ih => exact ih
  | @and _ _ _ r _ _ =>
    intro _ j Γ' ts hr
    cases r with
    | none => cases hr
    | some p => cases hr; trivial
  | @not _ _ _ r _ _ =>
    intro _ j Γ' ts hr
    cases r with
    | none => cases hr; trivial
    | some p => cases hr

/-- Whether the node is a match of `_` or `__` (sec-white-space-syntax). -/
def isRun : PNode → Bool
  | .node n _ _ _ => n == NT.OptionalWhiteSpace || n == NT.RequiredWhiteSpace
  | .ext _ _ _ => false

/-- The node of the parse tree of sec-grammar-notation-goal for a node of the tree with `_` and
    `__`. -/
def hid : PNode → PNode
  | .node n i j cs => .node n i j (hideL cs)
  | .ext x i j => .ext x i j

/-- The hidden nonterminals are `_` and `__` (sec-grammar-notation-productions). -/
theorem hidden_table : (List.range grammar.rules.size).all (fun n =>
    grammar.hidden n == (n == NT.OptionalWhiteSpace || n == NT.RequiredWhiteSpace)) = true := by
  decide +kernel

/-- The parse tree has the nodes other than those of `_` and `__` (sec-grammar-notation-goal). -/
theorem hideL_filter {S : Array Nat} {X : Ext} : ∀ {ts : Forest}, DerL S X ts →
    hideL ts = (ts.filter (!isRun ·)).map hid
  | [], _ => rfl
  | .ext x i j :: ts, h => by simp [hideL, hideT, isRun, hid, hideL_filter h.2]
  | .node n i j cs :: ts, h => by
    obtain ⟨⟨⟨-, -, b, Γ, Δ, hb, hm⟩, -⟩, h2⟩ := h
    have h3 := List.all_eq_true.mp hidden_table n (List.mem_range.mpr (lt_of_getElem? hb))
    rw [beq_iff_eq] at h3
    simp only [hideL, hideT, hideL_filter h2, h3]
    by_cases hr : (n == NT.OptionalWhiteSpace || n == NT.RequiredWhiteSpace) = true
    · have hcs : cs = [] := by
        refine forest_nil hm ?_ rfl
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hr
        rcases hr with rfl | rfl
        · have : grammar.rules[NT.OptionalWhiteSpace]? = some rule0 := by decide +kernel
          rw [this] at hb; cases hb; decide
        · have : grammar.rules[NT.RequiredWhiteSpace]? = some rule1 := by decide +kernel
          rw [this] at hb; cases hb; decide
      subst hcs
      simp [hr, isRun, hideL]
    · rw [Bool.not_eq_true] at hr
      simp [hr, isRun, hid]

/-! ## Corresponding lists -/

/-- Two lists correspond item by item (sec-grammar-notation-goal). -/
inductive All₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All₂ R [] []
  | cons {a b as bs} : R a b → All₂ R as bs → All₂ R (a :: as) (b :: bs)

namespace All₂
variable {α β γ : Type} {R : α → β → Prop}

/-- Corresponding lists have the same images (sec-grammar-notation-goal). -/
theorem map_eq {f : α → γ} {g : β → γ} (hf : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, All₂ R l l' → l.map f = l'.map g
  | _, _, nil => rfl
  | _, _, cons h hs => by simp [hf _ _ h, map_eq hf hs]

/-- Corresponding lists after a map of each side (sec-grammar-notation-goal). -/
theorem map {α' β' : Type} {R' : α' → β' → Prop} {f : α → α'} {g : β → β'}
    (hf : ∀ a b, R a b → R' (f a) (g b)) :
    ∀ {l : List α} {l' : List β}, All₂ R l l' → All₂ R' (l.map f) (l'.map g)
  | _, _, nil => nil
  | _, _, cons h hs => cons (hf _ _ h) (map hf hs)

/-- Corresponding lists after a partial map (sec-grammar-notation-goal). -/
theorem filterMap {α' β' : Type} {R' : α' → β' → Prop} {f : α → Option α'} {g : β → Option β'}
    (hf : ∀ a b, R a b → (f a = none ∧ g b = none) ∨ ∃ x y, f a = some x ∧ g b = some y ∧ R' x y) :
    ∀ {l : List α} {l' : List β}, All₂ R l l' → All₂ R' (l.filterMap f) (l'.filterMap g)
  | _, _, nil => nil
  | _, _, cons h hs => by
    rcases hf _ _ h with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
    · simp only [List.filterMap_cons, h1, h2]; exact filterMap hf hs
    · simp only [List.filterMap_cons, h1, h2]; exact cons h3 (filterMap hf hs)

/-- Corresponding lists have the same length (sec-grammar-notation-goal). -/
theorem isEmpty_eq : ∀ {l : List α} {l' : List β}, All₂ R l l' → l.isEmpty = l'.isEmpty
  | _, _, nil => rfl
  | _, _, cons _ _ => rfl

end All₂

/-! ## Corresponding trees -/

section
variable {S₁ S₂ : Array Nat} {X₁ X₂ : Ext}

/-- Corresponding trees of the parse trees of two texts (notation.ws.optional): they come from trees
    of matches with the same item. -/
def H (S₁ : Array Nat) (X₁ : Ext) (S₂ : Array Nat) (X₂ : Ext) (t₁ t₂ : PNode) : Prop :=
  ∃ v₁ v₂, t₁ = hid v₁ ∧ t₂ = hid v₂ ∧ DerT S₁ X₁ v₁ ∧ DerT S₂ X₂ v₂ ∧
    itemT S₁ v₁ = itemT S₂ v₂ ∧ itemT S₁ v₁ ≠ .ws

/-- Whether an item is a tree (sec-grammar-notation-goal). -/
def isTree : Item → Bool
  | .char _ | .ws => false
  | _ => true

/-- A tree is a match of `_` or `__` or has a tree as its item (sec-grammar-notation-goal). -/
theorem isTree_item (S : Array Nat) (t : PNode) : isTree (itemT S t) = !isRun t := by
  cases t with
  | node n i j cs =>
    simp only [itemT, isRun]
    split <;> rename_i h
    · rcases h with rfl | rfl <;> rfl
    · have : (n == NT.OptionalWhiteSpace || n == NT.RequiredWhiteSpace) = false := by
        simpa using h
      simp [isTree, this]
  | ext => rfl

/-- The trees among the items (sec-grammar-notation-goal). -/
theorem trees_items (S : Array Nat) : ∀ (ts : Forest) (i j : Nat),
    (items S i j ts).filter isTree = (ts.filter (!isRun ·)).map (itemT S)
  | [], i, j => by simp [items, isTree]
  | t :: ts, i, j => by
    simp only [items, List.filter_append, List.filter_cons, trees_items S ts, isTree_item]
    cases isRun t <;> simp [isTree]

/-- **Two texts with the same items have corresponding trees** (notation.ws.optional). -/
theorem kids_rel {i₁ j₁ i₂ j₂ : Nat} {c₁ c₂ : Forest} (d₁ : DerL S₁ X₁ c₁) (d₂ : DerL S₂ X₂ c₂)
    (h : items S₁ i₁ j₁ c₁ = items S₂ i₂ j₂ c₂) : All₂ (H S₁ X₁ S₂ X₂) (hideL c₁) (hideL c₂) := by
  have h1 := congrArg (List.filter isTree) h
  rw [trees_items, trees_items] at h1
  rw [hideL_filter d₁, hideL_filter d₂]
  have e₁ : ∀ t ∈ c₁.filter (!isRun ·), DerT S₁ X₁ t ∧ itemT S₁ t ≠ .ws := by
    intro t ht
    rw [List.mem_filter] at ht
    refine ⟨d₁.mem t ht.1, fun h => ?_⟩
    have := isTree_item S₁ t
    rw [h, ht.2] at this; cases this
  have e₂ : ∀ t ∈ c₂.filter (!isRun ·), DerT S₂ X₂ t := by
    intro t ht
    exact d₂.mem t (List.mem_filter.mp ht).1
  generalize c₁.filter (!isRun ·) = l₁ at h1 e₁
  generalize c₂.filter (!isRun ·) = l₂ at h1 e₂
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => exact .nil
    | cons => cases h1
  | cons a l₁ ih => cases l₂ with
    | nil => cases h1
    | cons b l₂ =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h1
      exact .cons ⟨a, b, rfl, rfl, (e₁ a (.head _)).1, e₂ b (.head _), h1.1, (e₁ a (.head _)).2⟩
        (ih (fun t h => e₁ t (.tail _ h)) l₂ h1.2 (fun t h => e₂ t (.tail _ h)))

/-- Corresponding nodes of the nonterminal `n` (notation.ws.optional). -/
structure N (S₁ : Array Nat) (X₁ : Ext) (S₂ : Array Nat) (X₂ : Ext) (n i₁ j₁ : Nat) (c₁ : Forest)
    (i₂ j₂ : Nat) (c₂ : Forest) : Prop where
  d₁ : DerT S₁ X₁ (.node n i₁ j₁ c₁)
  d₂ : DerT S₂ X₂ (.node n i₂ j₂ c₂)
  its : items S₁ i₁ j₁ c₁ = items S₂ i₂ j₂ c₂

/-- Corresponding trees are nodes of one nonterminal, or matches of one external nonterminal with
    the same text (notation.ws.optional). -/
theorem H.cases (hX₁ : ExtSound External.mayBeEmpty S₁ X₁) (hX₂ : ExtSound External.mayBeEmpty S₂ X₂)
    {t₁ t₂ : PNode} (h : H S₁ X₁ S₂ X₂ t₁ t₂) :
    (∃ n i₁ j₁ c₁ i₂ j₂ c₂, t₁ = .node n i₁ j₁ (hideL c₁) ∧ t₂ = .node n i₂ j₂ (hideL c₂) ∧
      N S₁ X₁ S₂ X₂ n i₁ j₁ c₁ i₂ j₂ c₂) ∨
    ∃ x a₁ b₁ a₂ b₂, t₁ = .ext x a₁ b₁ ∧ t₂ = .ext x a₂ b₂ ∧ X₁ x a₁ = some b₁ ∧
      X₂ x a₂ = some b₂ ∧ slice S₁ a₁ b₁ = slice S₂ a₂ b₂ ∧ a₁ ≤ b₁ ∧ b₁ ≤ S₁.size ∧ a₂ ≤ b₂ ∧
      b₂ ≤ S₂.size ∧ (External.mayBeEmpty x = false → a₁ < b₁ ∧ a₂ < b₂) := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, h, hw⟩ := h
  cases v₁ with
  | node n i₁ j₁ c₁ =>
    simp only [itemT] at h hw
    split at h
    · rename_i hn; simp [hn] at hw
    · cases v₂ with
      | node m i₂ j₂ c₂ =>
        simp only [itemT] at h
        split at h
        · cases h
        · rw [Item.node.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact .inl ⟨n, i₁, j₁, c₁, i₂, j₂, c₂, rfl, rfl, d₁, d₂, h⟩
      | ext => cases h
  | ext x a₁ b₁ =>
    cases v₂ with
    | node m i₂ j₂ c₂ =>
      simp only [itemT] at h
      split at h <;> cases h
    | ext y a₂ b₂ =>
      simp only [itemT, Item.ext.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h1 := hX₁ _ _ _ d₁
      have h2 := hX₂ _ _ _ d₂
      refine .inr ⟨x, a₁, b₁, a₂, b₂, rfl, rfl, d₁, d₂, h, h1.1, h1.2.1, h2.1, h2.2.1, fun h3 => ?_⟩
      have e1 : b₁ ≠ a₁ := fun h4 => by have := h1.2.2 h4; rw [h3] at this; cases this
      have e2 : b₂ ≠ a₂ := fun h4 => by have := h2.2.2 h4; rw [h3] at this; cases this
      omega

/-- Corresponding trees have the same label (notation.ws.optional). -/
theorem H.label_eq {t₁ t₂ : PNode} (h : H S₁ X₁ S₂ X₂ t₁ t₂) : t₁.label = t₂.label := by
  obtain ⟨v₁, v₂, rfl, rfl, d₁, d₂, h, hw⟩ := h
  cases v₁ with
  | node n i₁ j₁ c₁ =>
    simp only [itemT] at h hw
    split at h
    · rename_i hn; simp [hn] at hw
    · cases v₂ with
      | node m i₂ j₂ c₂ =>
        simp only [itemT] at h
        split at h
        · cases h
        · rw [Item.node.injEq] at h; rw [h.1]; rfl
      | ext => cases h
  | ext x a₁ b₁ =>
    cases v₂ with
    | node m i₂ j₂ c₂ => simp only [itemT] at h; split at h <;> cases h
    | ext y a₂ b₂ => simp only [itemT, Item.ext.injEq] at h; rw [h.1]; rfl

/-! ## Taking corresponding children -/

/-- The first children with a label correspond (sec-grammar-notation-abstract-syntax). -/
theorem pick_rel (ls : List Label) : ∀ {cs₁ cs₂ : Forest} (h₁ : hasLabel ls cs₁ = true)
    (h₂ : hasLabel ls cs₂ = true), All₂ (H S₁ X₁ S₂ X₂) cs₁ cs₂ →
      H S₁ X₁ S₂ X₂ (pick ls cs₁ h₁).1 (pick ls cs₂ h₂).1
  | _, _, h₁, _, .nil => absurd h₁ (by simp [hasLabel])
  | a :: _, b :: _, h₁, h₂, .cons h hs => by
    have hl := h.label_eq
    unfold pick
    by_cases hc : ls.contains a.label = true
    · rw [dite_eq_left hc, dite_eq_left (hl ▸ hc)]; exact h
    · rw [dite_eq_right hc, dite_eq_right (hl ▸ hc)]; exact pick_rel ls _ _ hs

/-- The required children correspond (sec-grammar-notation-abstract-syntax). -/
theorem need_rel {n i₁ j₁ i₂ j₂ : Nat} {cs₁ cs₂ : Forest} (h₁ : Ok (.node n i₁ j₁ cs₁))
    (h₂ : Ok (.node n i₂ j₂ cs₂)) (ls : List Label) (hr : ls ∈ reqs n)
    (h : All₂ (H S₁ X₁ S₂ X₂) cs₁ cs₂) :
    H S₁ X₁ S₂ X₂ (need h₁ ls hr).1 (need h₂ ls hr).1 := pick_rel ls _ _ h

/-- The optional children correspond (sec-grammar-notation-abstract-syntax). -/
theorem pickq_rel (ls : List Label) : ∀ {cs₁ cs₂ : Forest}, All₂ (H S₁ X₁ S₂ X₂) cs₁ cs₂ →
    (pick? ls cs₁ = none ∧ pick? ls cs₂ = none) ∨
      ∃ r₁ r₂, pick? ls cs₁ = some r₁ ∧ pick? ls cs₂ = some r₂ ∧ H S₁ X₁ S₂ X₂ r₁.1 r₂.1
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | a :: _, b :: _, .cons h hs => by
    have hl := h.label_eq
    unfold pick?
    by_cases hc : ls.contains a.label = true
    · rw [dite_eq_left hc, dite_eq_left (hl ▸ hc)]; exact .inr ⟨_, _, rfl, rfl, h⟩
    · rw [dite_eq_right hc, dite_eq_right (hl ▸ hc)]
      rcases pickq_rel ls hs with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, h3⟩
      · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
      · exact .inr ⟨_, _, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩

/-- The children with a label correspond (sec-grammar-notation-abstract-syntax). -/
theorem picks_rel (ls : List Label) : ∀ {cs₁ cs₂ : Forest}, All₂ (H S₁ X₁ S₂ X₂) cs₁ cs₂ →
    All₂ (fun a b => H S₁ X₁ S₂ X₂ a.1 b.1) (picks ls cs₁) (picks ls cs₂)
  | _, _, .nil => .nil
  | a :: _, b :: _, .cons h hs => by
    have hl := h.label_eq
    have ih := (picks_rel ls hs)
    unfold picks
    by_cases hc : ls.contains a.label = true
    · rw [dite_eq_left hc, dite_eq_left (hl ▸ hc)]
      refine .cons h (All₂.map ?_ ih); intro _ _ h; exact h
    · rw [dite_eq_right hc, dite_eq_right (hl ▸ hc)]
      refine All₂.map ?_ ih; intro _ _ h; exact h

/-! ## Texts -/

/-- A part of a range (sec-grammar-notation-semantics). -/
theorem slice_part (S : Array Nat) {i j a b : Nat} (h : i + b ≤ j) :
    slice S (i + a) (i + b) = ((slice S i j).take b).drop a := by
  apply List.ext_getElem?
  intro k
  rw [slice_get, List.getElem?_drop, List.getElem?_take, slice_get, Nat.add_assoc]
  by_cases h1 : k < i + b - (i + a)
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- Equal ranges have equal lengths (sec-grammar-notation-semantics). -/
theorem len_eq {i₁ j₁ i₂ j₂ : Nat} (h : slice S₁ i₁ j₁ = slice S₂ i₂ j₂) (h₁ : j₁ ≤ S₁.size)
    (h₂ : j₂ ≤ S₂.size) : j₁ - i₁ = j₂ - i₂ := by
  have := congrArg List.length h
  rwa [slice_length S₁ h₁, slice_length S₂ h₂] at this

/-- The rest after the longest prefix (sec-white-space). -/
theorem drop_takeWhile (p : Nat → Bool) : ∀ l : List Nat,
    l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | c :: cs => by
    by_cases h : p c = true
    · simp [h, drop_takeWhile p cs]
    · simp [h]

/-- The text without the white space at its ends (sec-white-space). -/
def trim (l : List Nat) : List Nat :=
  ((l.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- **The text of a fragment depends on the text of its leaf only**
    (sec-grammar-notation-abstract-syntax). -/
theorem jsOf_text (C : Ctx) (k : JsKind) (t : PNode) (h1 : t.start ≤ t.stop) (h2 : t.stop ≤ C.S.size) :
    (C.jsOf k t).text = cpsToString (if k = .program then slice C.S t.start t.stop
      else trim (slice C.S t.start t.stop)) := by
  have key : (let a := min (C.skipWs t.start) t.stop; C.str a (C.trimWsEnd a t.stop)) =
      cpsToString (trim (slice C.S t.start t.stop)) := by
    have e1 : min (C.skipWs t.start) t.stop =
        t.start + ((slice C.S t.start t.stop).takeWhile isWs).length := by
      show min (t.start + ((slice C.S t.start C.S.size).takeWhile isWs).length) t.stop = _
      rw [slice_append C.S h1 h2, List.takeWhile_append]
      have hl := slice_length C.S (i := t.start) h2
      have hle := (List.takeWhile_prefix isWs (l := slice C.S t.start t.stop)).length_le
      split
      · rename_i h3; rw [List.length_append, h3, hl]; omega
      · omega
    have e2 : slice C.S (t.start + ((slice C.S t.start t.stop).takeWhile isWs).length) t.stop =
        (slice C.S t.start t.stop).dropWhile isWs := by
      have hle := (List.takeWhile_prefix isWs (l := slice C.S t.start t.stop)).length_le
      have hl := slice_length C.S (i := t.start) h2
      have := slice_part C.S (i := t.start) (j := t.stop)
        (a := ((slice C.S t.start t.stop).takeWhile isWs).length) (b := t.stop - t.start) (by omega)
      rw [show t.start + (t.stop - t.start) = t.stop by omega,
        List.take_of_length_le (by omega)] at this
      rw [this, drop_takeWhile]
    show cpsToString (slice C.S _ (C.trimWsEnd _ t.stop)) = _
    rw [e1]
    generalize ha : t.start + ((slice C.S t.start t.stop).takeWhile isWs).length = a at e2 ⊢
    have hle := (List.takeWhile_prefix isWs (l := slice C.S t.start t.stop)).length_le
    have hl := slice_length C.S (i := t.start) h2
    have hat : a ≤ t.stop := by omega
    have hm := slice_length C.S (i := a) h2
    have hle' := (List.takeWhile_prefix isWs (l := (slice C.S a t.stop).reverse)).length_le
    rw [List.length_reverse] at hle'
    show cpsToString (slice C.S a (t.stop -
      ((slice C.S a t.stop).reverse.takeWhile isWs).length)) = _
    have h3 := slice_part C.S (i := a) (j := t.stop) (a := 0)
      (b := (slice C.S a t.stop).length - ((slice C.S a t.stop).reverse.takeWhile isWs).length)
      (by omega)
    rw [Nat.add_zero, List.drop_zero] at h3
    rw [show t.stop - ((slice C.S a t.stop).reverse.takeWhile isWs).length = a +
      ((slice C.S a t.stop).length - ((slice C.S a t.stop).reverse.takeWhile isWs).length) by omega,
      h3, trim, ← e2, ← drop_takeWhile isWs (slice C.S a t.stop).reverse, List.drop_reverse,
      List.reverse_reverse]
  cases k <;> first | rfl | simpa [Ctx.jsOf, Ctx.js] using key

end

end SvelteSyntax.Pkg00Front03
