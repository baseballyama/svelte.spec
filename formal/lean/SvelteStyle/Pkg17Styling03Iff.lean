/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: when `sheetErrors` gives each code
  (sec-style-early-errors-list), for every style sheet. The conditions are those of
  `Pkg17Styling03.lean`; the subcommand `css-errors` runs `sheetErrors`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling03

namespace SvelteStyle.Pkg17Styling03

open SvelteStyle

/-! ## The rules of a style sheet -/

/-- What the checks know of the rules `up` that contain a rule: the closest one, its parent rule, and
    whether that has a parent rule (sec-style-sheet-abstract-syntax). -/
def parentInfo : List (List Cx) → Option ParentInfo
  | [] => none
  | p :: up => some ⟨p, !up.isEmpty⟩

theorem parentInfo_isSome (up : List (List Cx)) : (parentInfo up).isSome = !up.isEmpty := by
  cases up <;> rfl

theorem parentInfo_cons (sel : List Cx) (anc : List (List Cx)) :
    some ⟨sel, (parentInfo anc).isSome⟩ = parentInfo (sel :: anc) := by
  cases anc <;> rfl

theorem RuleIn.tail {anc : List (List Cx)} {i : Item} {is : List Item} {up : List (List Cx)} {sel : List Cx}
    {block : List Item} (h : RuleIn anc is up sel block) : RuleIn anc (i :: is) up sel block := by
  cases h with
  | here h => exact .here (List.mem_cons_of_mem _ h)
  | rule h h' => exact .rule (List.mem_cons_of_mem _ h) h'
  | «at» h h' => exact .at (List.mem_cons_of_mem _ h) h'

/-- The codes of a list of items are those of the rules that occur in it, at any depth, each with its
    parent rule (sec-style-early-errors-list). -/
theorem mem_itemsErrs (x : String) (anc : List (List Cx)) (items : List Item) :
    x ∈ itemsErrs (parentInfo anc) items ↔
      ∃ up sel block, RuleIn anc items up sel block ∧ x ∈ ruleErrs (parentInfo up) sel block := by
  constructor
  · exact go anc items
  · rintro ⟨up, sel, block, h, hx⟩
    induction h with
    | here h => exact member_rule h (.inl hx)
    | rule h _ ih => exact member_rule h (.inr (ih hx))
    | «at» h _ ih => exact member_at h (ih hx)
where
  go (anc : List (List Cx)) : (items : List Item) → x ∈ itemsErrs (parentInfo anc) items →
      ∃ up sel block, RuleIn anc items up sel block ∧ x ∈ ruleErrs (parentInfo up) sel block
    | [], h => by simp [itemsErrs] at h
    | .rule sel block :: is, h => by
      rw [itemsErrs, parentInfo_cons, List.mem_append, List.mem_append] at h
      rcases h with (h | h) | h
      · exact ⟨anc, sel, block, .here List.mem_cons_self, h⟩
      · obtain ⟨up, sel', block', h1, h2⟩ := go (sel :: anc) block h
        exact ⟨up, sel', block', .rule List.mem_cons_self h1, h2⟩
      · obtain ⟨up, sel', block', h1, h2⟩ := go anc is h
        exact ⟨up, sel', block', h1.tail, h2⟩
    | .at _ _ (some b) :: is, h => by
      rw [itemsErrs, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨up, sel', block', h1, h2⟩ := go anc b h
        exact ⟨up, sel', block', .at List.mem_cons_self h1, h2⟩
      · obtain ⟨up, sel', block', h1, h2⟩ := go anc is h
        exact ⟨up, sel', block', h1.tail, h2⟩
    | .at _ _ none :: is, h => by
      rw [itemsErrs] at h
      · obtain ⟨up, sel', block', h1, h2⟩ := go anc is h
        exact ⟨up, sel', block', h1.tail, h2⟩
      all_goals simp
    | .decl _ _ :: is, h => by
      rw [itemsErrs] at h
      · obtain ⟨up, sel', block', h1, h2⟩ := go anc is h
        exact ⟨up, sel', block', h1.tail, h2⟩
      all_goals simp
  step {anc : List (List Cx)} (i : Item) (is : List Item) (h : x ∈ itemsErrs (parentInfo anc) is) :
      x ∈ itemsErrs (parentInfo anc) (i :: is) := by
    match i with
    | .rule _ _ => rw [itemsErrs]; exact List.mem_append_right _ h
    | .at _ _ (some _) => rw [itemsErrs]; exact List.mem_append_right _ h
    | .at _ _ none => rw [itemsErrs] <;> first | exact h | simp
    | .decl _ _ => rw [itemsErrs] <;> first | exact h | simp
  member_rule {anc : List (List Cx)} {sel : List Cx} {block : List Item} : {items : List Item} →
      .rule sel block ∈ items →
      (x ∈ ruleErrs (parentInfo anc) sel block ∨ x ∈ itemsErrs (parentInfo (sel :: anc)) block) →
      x ∈ itemsErrs (parentInfo anc) items
    | i :: is, hm, h => by
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [itemsErrs, parentInfo_cons, List.mem_append, List.mem_append]; exact .inl h
      · exact step i is (member_rule hm h)
  member_at {anc : List (List Cx)} {n q : String} {b : List Item} : {items : List Item} →
      .at n q (some b) ∈ items → x ∈ itemsErrs (parentInfo anc) b → x ∈ itemsErrs (parentInfo anc) items
    | i :: is, hm, h => by
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [itemsErrs, List.mem_append]; exact .inl h
      · exact step i is (member_at hm h)

/-! ## The complex selectors of a rule -/

/-- `c` is in the arguments of a pseudo-class among `ss`, at any depth. -/
def ArgSels (ss : List Simple) (c : Cx) : Prop :=
  ∃ n a, .pc n (some a) ∈ ss ∧ (c ∈ a ∨ ArgOf a c)

theorem argOf_iff (cs : List Cx) (c : Cx) :
    ArgOf cs c ↔ ∃ d ∈ cs, ∃ r ∈ d.rels, ArgSels r.sels c := by
  constructor
  · intro h
    cases h with
    | here h1 h2 h3 h4 => exact ⟨_, h1, _, h2, _, _, h3, .inl h4⟩
    | deep h1 h2 h3 h4 => exact ⟨_, h1, _, h2, _, _, h3, .inr h4⟩
  · rintro ⟨d, h1, r, h2, n, a, h3, h4 | h4⟩
    · exact .here h1 h2 h3 h4
    · exact .deep h1 h2 h3 h4

mutual

/-- The codes of a list of complex selectors: those of its elements and those of the complex selectors
    in their pseudo-class arguments, at any depth (sec-style-early-errors-list). -/
theorem mem_cxsErrs (x : String) (hp ia : Bool) (cs : List Cx) : x ∈ cxsErrs hp ia cs ↔
    (∃ c ∈ cs, x ∈ cxOwnErrs hp ia c) ∨ ∃ c, ArgOf cs c ∧ x ∈ cxOwnErrs hp true c := by
  match cs with
  | [] => simp [cxsErrs, argOf_iff]
  | ⟨i, rels⟩ :: cs =>
    simp only [cxsErrs, List.mem_append, mem_cxsErrs x hp ia cs, mem_relsArgErrs x hp rels, argOf_iff,
      List.mem_cons, or_and_right, exists_or, exists_eq_left]
    simp only [or_assoc, or_left_comm]

theorem mem_relsArgErrs (x : String) (hp : Bool) (rs : List Rel) : x ∈ relsArgErrs hp rs ↔
    ∃ c, (∃ r ∈ rs, ArgSels r.sels c) ∧ x ∈ cxOwnErrs hp true c := by
  match rs with
  | [] => simp [relsArgErrs]
  | ⟨i, cb, sels⟩ :: rs =>
    simp only [relsArgErrs, List.mem_append, mem_selsArgErrs x hp sels, mem_relsArgErrs x hp rs,
      List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem mem_selsArgErrs (x : String) (hp : Bool) (ss : List Simple) : x ∈ selsArgErrs hp ss ↔
    ∃ c, ArgSels ss c ∧ x ∈ cxOwnErrs hp true c := by
  match ss with
  | [] => simp [selsArgErrs, ArgSels]
  | .pc n (some a) :: ss =>
    simp only [selsArgErrs, List.mem_append, mem_cxsErrs x hp true a, mem_selsArgErrs x hp ss]
    constructor
    · rintro ((⟨c, h1, h2⟩ | ⟨c, h1, h2⟩) | ⟨c, ⟨n', a', h1, h2⟩, h3⟩)
      · exact ⟨c, ⟨n, a, List.mem_cons_self, .inl h1⟩, h2⟩
      · exact ⟨c, ⟨n, a, List.mem_cons_self, .inr h1⟩, h2⟩
      · exact ⟨c, ⟨n', a', List.mem_cons_of_mem _ h1, h2⟩, h3⟩
    · rintro ⟨c, ⟨n', a', h1, h2⟩, h3⟩
      rcases List.mem_cons.mp h1 with h1 | h1
      · cases h1
        rcases h2 with h2 | h2
        · exact .inl (.inl ⟨c, h2, h3⟩)
        · exact .inl (.inr ⟨c, h2, h3⟩)
      · exact .inr ⟨c, ⟨n', a', h1, h2⟩, h3⟩
  | .pc n none :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .nest :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .type _ _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .id _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .cls _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .attr _ _ _ _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .pe _ _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .nth _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .pct _ :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]
  | .scope :: ss => simp [selsArgErrs, mem_selsArgErrs x hp ss, ArgSels]

end

/-! ## The first element with a property -/

theorem find_split {α : Type} (p : α → Bool) (l : List α) :
    (l.findIdx? p = none ∧ ∀ r ∈ l, p r = false) ∨
    ∃ pre g post, l = pre ++ g :: post ∧ p g = true ∧ (∀ r ∈ pre, p r = false) ∧
      l.findIdx? p = some pre.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases ha : p a with
    | true => exact .inr ⟨[], a, l, rfl, ha, by simp, by simp [List.findIdx?_cons, ha]⟩
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨pre, g, post, rfl, h2, h3, h4⟩
      · exact .inl ⟨by simp [List.findIdx?_cons, ha, h1], by simpa [ha] using h2⟩
      · exact .inr ⟨a :: pre, g, post, rfl, h2, by simpa [ha] using h3, by
          simp [List.findIdx?_cons, ha, h4]⟩

theorem split_unique {α : Type} (p : α → Bool) : {pre pre' : List α} → {g g' : α} → {post post' : List α} →
    pre ++ g :: post = pre' ++ g' :: post' → p g = true → p g' = true → (∀ r ∈ pre, p r = false) →
    (∀ r ∈ pre', p r = false) → pre = pre' ∧ g = g' ∧ post = post'
  | [], [], _, _, _, _, h, _, _, _, _ => by simpa using h
  | [], b :: _, _, _, _, _, h, hg, _, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := h' b List.mem_cons_self
    rw [← h.1, hg] at this; cases this
  | a :: _, [], _, _, _, _, h, _, hg, h', _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := h' a List.mem_cons_self
    rw [h.1, hg] at this; cases this
  | a :: pre, b :: pre', _, _, _, _, h, hg, hg', h1, h2 => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := split_unique p h.2 hg hg' (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
      (fun r hr => h2 r (List.mem_cons_of_mem _ hr))
    exact ⟨by rw [h.1, this.1], this.2⟩

theorem isBare_iff (s : Simple) : s.isBareGlobal = true ↔ s = .pc "global" none := by
  unfold Simple.isBareGlobal
  split <;> simp_all

theorem starts_iff (r : Rel) : r.startsBlock = true ↔ Starts r := by
  unfold Rel.startsBlock Starts
  cases r.sels with
  | nil => simp
  | cons s ss => simp [isBare_iff]

theorem lone_iff (c : Cx) (r : Rel) (hr : r ∈ c.rels) :
    (c.rels.length = 1 ∧ r.loneBare = true) ↔ Lone c := by
  have hb : r.loneBare = true ↔ r.sels = [.pc "global" none] := by
    unfold Rel.loneBare; split <;> simp_all
  unfold Lone
  match h : c.rels, hr with
  | [r'], hr =>
    have : r = r' := by simpa [h] using hr
    subst this
    simp [hb]
  | _ :: _ :: _, _ => simp

theorem loneBlock_iff (sel : List Cx) : isLoneGlobal sel = true ↔ LoneBlock sel := by
  unfold isLoneGlobal LoneBlock Lone
  constructor
  · intro h
    split at h
    · exact ⟨_, rfl, _, rfl, rfl⟩
    · cases h
  · rintro ⟨⟨i, rels⟩, rfl, ⟨j, cb, sels⟩, h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    rfl

/-! ## The errors of a complex selector -/

theorem mem_globalSimpleErrs (x : String) (c : Cx) (r : Rel) (k : Nat) (s : Simple) :
    x ∈ globalSimpleErrs c r k s ↔ ∃ a, s = .pc "global" a ∧
      ((x = "css_global_invalid_selector_list" ∧ k ≠ 0 ∧
          ∃ c' cs r' rs n ns ss, a = some (c' :: cs) ∧ c'.rels = r' :: rs ∧ r'.sels = .type n ns :: ss) ∨
       (x = "css_type_selector_invalid_placement" ∧ ∃ n ns, r.sels[k + 1]? = some (.type n ns)) ∨
       (x = "css_global_invalid_selector" ∧
          ∃ l, a = some l ∧ 1 < l.length ∧ (1 < c.rels.length ∨ 1 < r.sels.length))) := by
  unfold globalSimpleErrs
  split
  · rename_i a
    have ht : ((r.sels[k + 1]?.map Simple.isType).getD false = true) ↔
        ∃ n ns, r.sels[k + 1]? = some (.type n ns) := by
      cases r.sels[k + 1]? with
      | none => simp
      | some s => cases s <;> simp [Simple.isType]
    have h1 : ∀ x : String, x ∈ (match a with
        | some (⟨_, ⟨_, _, f :: _⟩ :: _⟩ :: _) =>
          if f.isType && k != 0 then ["css_global_invalid_selector_list"] else []
        | _ => []) ↔ x = "css_global_invalid_selector_list" ∧ k ≠ 0 ∧
          ∃ c' cs r' rs n ns ss, a = some (c' :: cs) ∧ c'.rels = r' :: rs ∧ r'.sels = .type n ns :: ss := by
      intro x
      split
      · rename_i i j cb f ss rs cs
        constructor
        · intro h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, bne_iff_ne] at hc
            refine ⟨by simpa using h, hc.2, ?_⟩
            cases f <;> simp [Simple.isType] at hc
            exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
          · cases h
        · rintro ⟨rfl, hk, c', cs', r', rs', n, ns, ss', h1, h2, h3⟩
          cases h1; cases h2; cases h3
          simp [Simple.isType, hk]
      · rename_i hno
        constructor
        · intro h; cases h
        · rintro ⟨rfl, hk, ⟨i, rels⟩, cs', ⟨j, cb, sels⟩, rs', n, ns, ss', h1, h2, h3⟩
          simp only at h2 h3
          subst h1 h2 h3
          exact absurd rfl (hno _ _ _ _ _ _ _)
    rw [List.mem_append, List.mem_append]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨a, rfl, .inl ((h1 x).mp h)⟩
      · refine ⟨a, rfl, .inr (.inl ?_)⟩
        split at h
        · rename_i hc; exact ⟨by simpa using h, ht.mp hc⟩
        · cases h
      · refine ⟨a, rfl, .inr (.inr ?_)⟩
        cases a with
        | none => cases h
        | some l =>
          simp only at h
          split at h
          · rename_i hc
            exact ⟨by simpa using h, l, rfl, by simpa using hc⟩
          · cases h
    · rintro ⟨a', he, h⟩
      cases he
      rcases h with h | ⟨h, h'⟩ | ⟨h, l, rfl, h'⟩
      · exact .inl (.inl ((h1 x).mpr h))
      · refine .inl (.inr ?_)
        rw [ite_eq_left (ht.mpr h')]; simp [h]
      · refine .inr ?_
        simp only
        rw [ite_eq_left (by simpa using h')]; simp [h]
  · rename_i hno
    constructor
    · intro h; cases h
    · rintro ⟨a, rfl, _⟩; exact absurd rfl (hno a)

/-- The codes of one complex selector (sec-style-early-errors-list): `hp` says whether its rule has a
    parent rule, `ia` whether it is in pseudo-class arguments. -/
theorem mem_cxOwnErrs (x : String) (hp ia : Bool) (c : Cx) : x ∈ cxOwnErrs hp ia c ↔
    (x = "css_global_block_invalid_placement" ∧ ia = true ∧
      ∃ pre g post, FirstGlobal c pre g post ∧ Starts g) ∨
    (x = "css_global_invalid_placement" ∧ ∃ pre g post, FirstGlobal c pre g post ∧
      (∃ a, GlobalAt g 0 (some a)) ∧ pre ≠ [] ∧ post ≠ [] ∧ ∃ r ∈ post, r.isGlobal = false) ∨
    (∃ r ∈ c.rels, ∃ k a, GlobalAt r k a ∧
      ((x = "css_global_invalid_selector_list" ∧ k ≠ 0 ∧
          ∃ c' cs r' rs n ns ss, a = some (c' :: cs) ∧ c'.rels = r' :: rs ∧ r'.sels = .type n ns :: ss) ∨
       (x = "css_type_selector_invalid_placement" ∧ ∃ n ns, r.sels[k + 1]? = some (.type n ns)) ∨
       (x = "css_global_invalid_selector" ∧
          ∃ l, a = some l ∧ 1 < l.length ∧ (1 < c.rels.length ∨ 1 < r.sels.length)))) ∨
    (x = "css_selector_invalid" ∧ ia = false ∧ hp = false ∧
      ∃ r rs, c.rels = r :: rs ∧ r.comb ≠ none) := by
  unfold cxOwnErrs
  simp only [List.mem_append]
  rw [or_assoc, or_assoc_first]
  refine or_congr ?_ (or_congr ?_ ?_)
  · -- the first global relative selector
    rcases find_split Rel.isGlobal c.rels with ⟨h1, h2⟩ | ⟨pre, g, post, h1, h2, h3, h4⟩
    · have hno : ∀ pre g post, ¬ FirstGlobal c pre g post := by
        rintro pre g post ⟨h, hg, _⟩
        have := h2 g (by rw [h]; simp)
        rw [hg] at this; cases this
      simp [h1, hno]
    · have hF : FirstGlobal c pre g post := ⟨h1, h2, h3⟩
      have hu : ∀ P : List Rel → Rel → List Rel → Prop,
          (∃ pre g post, FirstGlobal c pre g post ∧ P pre g post) ↔ P pre g post := by
        intro P
        constructor
        · rintro ⟨pre', g', post', ⟨h1', h2', h3'⟩, hP⟩
          obtain ⟨rfl, rfl, rfl⟩ := split_unique Rel.isGlobal (h1.symm.trans h1') h2 h2' h3 h3'
          exact hP
        · intro hP; exact ⟨pre, g, post, hF, hP⟩
      have hget : c.rels[pre.length]? = some g := by rw [h1]; simp
      have hdrop : c.rels.drop (pre.length + 1) = post := by
        rw [h1, List.drop_append]; simp
      have hlen : (pre.length + 1 ≠ c.rels.length) ↔ post ≠ [] := by
        rw [h1]; cases post <;> simp
      have harg : ((g.sels.head?.map fun s => match s with
            | .pc "global" (some _) => true
            | _ => false).getD false = true) ↔ ∃ a, GlobalAt g 0 (some a) := by
        unfold GlobalAt
        cases g.sels with
        | nil => simp
        | cons s ss =>
          simp only [List.head?_cons, Option.map_some, Option.getD_some, List.getElem?_cons_zero,
            Option.some.injEq]
          split <;> simp_all
      rw [hu, hu, h4]
      simp only [hget, hdrop, List.mem_append, Option.map_some, Option.getD_some, Option.bind_some]
      refine or_congr ?_ ?_
      · split
        · rename_i hc
          simp only [Bool.and_eq_true, starts_iff] at hc
          simp [hc]
        · rename_i hc
          simp only [Bool.and_eq_true, starts_iff] at hc
          simp only [List.not_mem_nil, false_iff]
          exact fun h => hc h.2
      · have hc : ((g.sels.head?.map fun s => match s with
              | .pc "global" (some _) => true
              | _ => false).getD false && pre.length != 0 && pre.length + 1 != c.rels.length &&
              post.any (fun r => !r.isGlobal)) = true ↔
            ((∃ a, GlobalAt g 0 (some a)) ∧ pre ≠ [] ∧ post ≠ [] ∧ ∃ r ∈ post, r.isGlobal = false) := by
          simp only [Bool.and_eq_true, harg, bne_iff_ne, hlen, List.any_eq_true, Bool.not_eq_true']
          simp only [ne_eq, List.length_eq_zero_iff, and_assoc]
        split
        · rename_i h; replace h := hc.mp h
          simp only [List.mem_singleton]
          exact ⟨fun hx => ⟨hx, h⟩, fun hx => hx.1⟩
        · rename_i h; replace h := fun y => h (hc.mpr y)
          simp only [List.not_mem_nil, false_iff]
          exact fun hx => h hx.2
  · -- the `:global` simple selectors
    simp only [List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?, mem_globalSimpleErrs]
    constructor
    · rintro ⟨r, hr, s, k, hs, a, rfl, h⟩
      exact ⟨r, hr, k, a, hs, h⟩
    · rintro ⟨r, hr, k, a, hs, h⟩
      exact ⟨r, hr, _, k, hs, a, rfl, h⟩
  · -- the leading combinator
    have hc : ((c.rels.head?.map fun r => r.comb.isSome).getD false = true) ↔
        ∃ r rs, c.rels = r :: rs ∧ r.comb ≠ none := by
      cases c.rels with
      | nil => simp
      | cons r rs => simp [Option.isSome_iff_ne_none]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', hc] at h
      simp only [List.mem_singleton]
      exact ⟨fun hx => ⟨hx, h.1.1, h.1.2, h.2⟩, fun hx => hx.1⟩
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', hc] at h
      simp only [List.not_mem_nil, false_iff]
      exact fun hx => h ⟨⟨hx.2.1, hx.2.2.1⟩, hx.2.2.2⟩
where
  or_assoc_first {a b c d : Prop} : (a ∨ (b ∨ (c ∨ d))) = ((a ∨ b) ∨ (c ∨ d)) := by
    simp [or_assoc]

/-! ## The errors of bare `:global` -/

theorem mem_bareGlobalErrs (x : String) (hp : Bool) (sel : List Cx) (block : List Item) (c : Cx) (idx : Nat)
    (r : Rel) (hr : r ∈ c.rels) : x ∈ bareGlobalErrs hp sel block c idx r ↔
    (x = "css_global_block_invalid_modifier_start" ∧ Starts r ∧ 1 < r.sels.length ∧ idx = 0 ∧ hp = false) ∨
    (x = "css_global_block_invalid_combinator" ∧ Starts r ∧
      (r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub ∨ r.comb = some .column)) ∨
    (x = "css_global_block_invalid_list" ∧ Lone c ∧ 1 < sel.length) ∨
    (x = "css_global_block_invalid_declaration" ∧ Lone c ∧ sel.length = 1 ∧ ∃ p v, .decl p v ∈ block) ∨
    (x = "css_global_block_invalid_modifier" ∧
      ∃ pre post, r.sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ []) := by
  have hdecl : block.any (fun | .decl .. => true | _ => false) = true ↔ ∃ p v, .decl p v ∈ block := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨i, hi, h⟩
      cases i <;> first | exact ⟨_, _, hi⟩ | cases h
    · rintro ⟨p, v, h⟩; exact ⟨_, h, rfl⟩
  have hls : Lone c → Starts r := by
    rintro ⟨r', h1, h2⟩
    have : r = r' := by simpa [h1] using hr
    subst this; exact ⟨[], h2⟩
  unfold bareGlobalErrs firstBareGlobal
  rcases find_split Simple.isBareGlobal r.sels with ⟨h1, h2⟩ | ⟨pre, g, post, h1, h2, h3, h4⟩
  · have hs : ¬ Starts r := by
      rintro ⟨ss, h⟩; have := h2 (.pc "global" none) (by rw [h]; simp); cases this
    have hl : ¬ Lone c := fun h => hs (hls h)
    have hm : ¬ ∃ pre post, r.sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ [] := by
      rintro ⟨p, q, h, _⟩; have := h2 (.pc "global" none) (by rw [h]; simp); cases this
    simp only [h1, hs, hl, hm, List.not_mem_nil, false_and, and_false, or_false]
  · have hg := (isBare_iff g).mp h2
    subst hg
    rw [h4]
    cases pre with
    | nil =>
      have hs : Starts r := ⟨post, h1⟩
      have hm : ¬ ∃ pre post, r.sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ [] := by
        rintro ⟨p, q, h, h5, h6⟩
        cases p with
        | nil => exact h6 rfl
        | cons a p =>
          rw [h1] at h; simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact h5 (by rw [← h.1]; exact List.mem_cons_self)
      simp only [List.length_nil, List.mem_append]
      have l1 := lone_iff c r hr
      have ite_mem : ∀ (b : Bool) (s : String), x ∈ (if b = true then [s] else []) ↔ x = s ∧ b = true := by
        intro b s; cases b <;> simp
      have hcomb : ∀ k : Comb, (r.comb == some k) = true ↔ r.comb = some k := by
        intro k; cases r.comb with
        | none => simp
        | some b => cases b <;> cases k <;> decide
      simp only [ite_mem]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hcomb,
        Bool.not_eq_true', hs, hm, true_and, and_false, or_false, or_assoc, and_assoc]
      simp only [← and_assoc (c := sel.length > 1), l1]
      refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun _ => ?_)))
      rw [← and_assoc, l1]
      exact and_congr_right fun _ => and_congr_right fun _ => hdecl
    | cons a pre =>
      have hs : ¬ Starts r := by
        rintro ⟨ss, h⟩
        rw [h1] at h; simp only [List.cons_append, List.cons.injEq] at h
        have := h3 a List.mem_cons_self
        rw [h.1] at this; cases this
      have hl : ¬ Lone c := fun h => hs (hls h)
      have hm : ∃ pre post, r.sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ [] :=
        ⟨a :: pre, post, h1, fun h => (by have := h3 _ h; cases this), by simp⟩
      show x ∈ ["css_global_block_invalid_modifier"] ↔ _
      simp only [hs, hl, hm, false_and, and_false, false_or, and_true, List.mem_singleton]

/-! ## Nesting selectors -/

/-- A nesting selector occurs at `(k :: ..)` in a compound selector. -/
def NestSels (ss : List Simple) (k : Nat) (p : List (Nat × Nat × Nat)) : Prop :=
  (ss[k]? = some .nest ∧ p = []) ∨ ∃ n a, ss[k]? = some (.pc n (some a)) ∧ NestAt a p

theorem nestAt_iff (cs : List Cx) (q : List (Nat × Nat × Nat)) : NestAt cs q ↔
    ∃ i j k p c r, q = (i, j, k) :: p ∧ cs[i]? = some c ∧ c.rels[j]? = some r ∧ NestSels r.sels k p := by
  constructor
  · intro h
    cases h with
    | here h1 h2 h3 => exact ⟨_, _, _, _, _, _, rfl, h1, h2, .inl ⟨h3, rfl⟩⟩
    | arg h1 h2 h3 h4 => exact ⟨_, _, _, _, _, _, rfl, h1, h2, .inr ⟨_, _, h3, h4⟩⟩
  · rintro ⟨i, j, k, p, c, r, rfl, h1, h2, ⟨h3, rfl⟩ | ⟨n, a, h3, h4⟩⟩
    · exact .here h1 h2 h3
    · exact .arg h1 h2 h3 h4

theorem nestSels_pc {n : String} {a : List Cx} {ss : List Simple} {p : List (Nat × Nat × Nat)} :
    NestSels (.pc n (some a) :: ss) 0 p ↔ NestAt a p := by
  constructor
  · rintro (⟨h, _⟩ | ⟨n', a', h, h'⟩)
    · simp at h
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Simple.pc.injEq] at h
      rw [h.2]; exact h'
  · exact fun h => .inr ⟨n, a, rfl, h⟩

theorem exists_cons {α : Type} (a : α) (l : List α) (P : Nat → α → Prop) :
    (∃ i x, (a :: l)[i]? = some x ∧ P i x) ↔ P 0 a ∨ ∃ i x, l[i]? = some x ∧ P (i + 1) x := by
  constructor
  · rintro ⟨i, x, h, hP⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact .inl hP
    | succ i => exact .inr ⟨i, x, by simpa using h, hP⟩
  · rintro (h | ⟨i, x, h, hP⟩)
    · exact ⟨0, a, by simp, h⟩
    · exact ⟨i + 1, x, by simpa using h, hP⟩

mutual

theorem cxsNest_pos (cs : List Cx) : 0 < cxsNestCount cs ↔ ∃ q, NestAt cs q := by
  have key : (∃ q, NestAt cs q) ↔
      ∃ (i : Nat) (c : Cx), cs[i]? = some c ∧ ∃ (j : Nat) (r : Rel), c.rels[j]? = some r ∧ ∃ k p, NestSels r.sels k p := by
    constructor
    · rintro ⟨q, h⟩
      obtain ⟨i, j, k, p, c, r, -, h1, h2, h3⟩ := (nestAt_iff cs q).mp h
      exact ⟨i, c, h1, j, r, h2, k, p, h3⟩
    · rintro ⟨i, c, h1, j, r, h2, k, p, h3⟩
      exact ⟨_, (nestAt_iff cs _).mpr ⟨i, j, k, p, c, r, rfl, h1, h2, h3⟩⟩
  rw [key]
  match cs with
  | [] => simp [cxsNestCount]
  | ⟨i, rels⟩ :: cs =>
    have ih := cxsNest_pos cs
    have key' : (∃ q, NestAt cs q) ↔
        ∃ (i : Nat) (c : Cx), cs[i]? = some c ∧ ∃ (j : Nat) (r : Rel), c.rels[j]? = some r ∧ ∃ k p, NestSels r.sels k p := by
      constructor
      · rintro ⟨q, h⟩
        obtain ⟨i, j, k, p, c, r, -, h1, h2, h3⟩ := (nestAt_iff cs q).mp h
        exact ⟨i, c, h1, j, r, h2, k, p, h3⟩
      · rintro ⟨i, c, h1, j, r, h2, k, p, h3⟩
        exact ⟨_, (nestAt_iff cs _).mpr ⟨i, j, k, p, c, r, rfl, h1, h2, h3⟩⟩
    rw [exists_cons (⟨i, rels⟩ : Cx) cs (fun _ c => ∃ (j : Nat) (r : Rel), c.rels[j]? = some r ∧ ∃ k p, NestSels r.sels k p),
      ← key', ← ih, ← relsNest_pos rels, cxsNestCount]
    omega

theorem relsNest_pos (rs : List Rel) : 0 < relsNestCount rs ↔
    ∃ (j : Nat) (r : Rel), rs[j]? = some r ∧ ∃ k p, NestSels r.sels k p := by
  match rs with
  | [] => simp [relsNestCount]
  | ⟨i, cb, sels⟩ :: rs =>
    rw [exists_cons (⟨i, cb, sels⟩ : Rel) rs (fun _ r => ∃ k p, NestSels r.sels k p), ← relsNest_pos rs,
      ← selsNest_pos sels, relsNestCount]
    omega

theorem selsNest_pos (ss : List Simple) : 0 < selsNestCount ss ↔ ∃ k p, NestSels ss k p := by
  match ss with
  | [] => simp [selsNestCount, NestSels]
  | s :: ss =>
    have hc : (∃ k p, NestSels (s :: ss) k p) ↔ (∃ p, NestSels [s] 0 p) ∨ ∃ k p, NestSels ss k p := by
      constructor
      · rintro ⟨k, p, h⟩
        cases k with
        | zero => exact .inl ⟨p, by simpa [NestSels] using h⟩
        | succ k => exact .inr ⟨k, p, by simpa [NestSels] using h⟩
      · rintro (⟨p, h⟩ | ⟨k, p, h⟩)
        · exact ⟨0, p, by simpa [NestSels] using h⟩
        · exact ⟨k + 1, p, by simpa [NestSels] using h⟩
    have hs : 0 < s.nestCount ↔ ∃ p, NestSels [s] 0 p := by
      match s with
      | .nest => simp [Simple.nestCount, NestSels]
      | .pc n (some a) => simp only [Simple.nestCount, nestSels_pc, cxsNest_pos a]
      | .pc _ none => simp [Simple.nestCount, NestSels]
      | .type _ _ => simp [Simple.nestCount, NestSels]
      | .id _ => simp [Simple.nestCount, NestSels]
      | .cls _ => simp [Simple.nestCount, NestSels]
      | .attr _ _ _ _ => simp [Simple.nestCount, NestSels]
      | .pe _ _ => simp [Simple.nestCount, NestSels]
      | .nth _ => simp [Simple.nestCount, NestSels]
      | .pct _ => simp [Simple.nestCount, NestSels]
      | .scope => simp [Simple.nestCount, NestSels]
    rw [hc, ← hs, ← selsNest_pos ss, selsNestCount]
    omega

end

/-- The nesting selectors other than the first simple selector of the first relative selector of the
    first complex selector. -/
theorem nest_not_first (c : Cx) (r : Rel) (ss : List Simple) (rs : List Rel) (cs : List Cx)
    (hc : c.rels = r :: rs) (hr : r.sels = .nest :: ss) :
    0 < selsNestCount ss + relsNestCount rs + cxsNestCount cs ↔
      ∃ q, NestAt (c :: cs) q ∧ q ≠ [(0, 0, 0)] := by
  constructor
  · intro h
    have : 0 < selsNestCount ss ∨ 0 < relsNestCount rs ∨ 0 < cxsNestCount cs := by omega
    rcases this with h | h | h
    · obtain ⟨k, p, h⟩ := (selsNest_pos ss).mp h
      refine ⟨(0, 0, k + 1) :: p, (nestAt_iff _ _).mpr ⟨0, 0, k + 1, p, c, r, rfl, rfl, by rw [hc]; rfl, ?_⟩, by simp⟩
      rw [hr]; simpa [NestSels] using h
    · obtain ⟨j, r', h1, k, p, h⟩ := (relsNest_pos rs).mp h
      exact ⟨(0, j + 1, k) :: p, (nestAt_iff _ _).mpr ⟨0, j + 1, k, p, c, r', rfl, rfl, by
        rw [hc]; simpa using h1, h⟩, by simp⟩
    · obtain ⟨q, h⟩ := (cxsNest_pos cs).mp h
      obtain ⟨i, j, k, p, c', r', rfl, h1, h2, h3⟩ := (nestAt_iff _ _).mp h
      exact ⟨(i + 1, j, k) :: p, (nestAt_iff _ _).mpr ⟨i + 1, j, k, p, c', r', rfl, by simpa using h1, h2, h3⟩,
        by simp⟩
  · rintro ⟨q, h, hq⟩
    obtain ⟨i, j, k, p, c', r', rfl, h1, h2, h3⟩ := (nestAt_iff _ _).mp h
    cases i with
    | succ i =>
      have : 0 < cxsNestCount cs := (cxsNest_pos cs).mpr
        ⟨_, (nestAt_iff _ _).mpr ⟨i, j, k, p, c', r', rfl, by simpa using h1, h2, h3⟩⟩
      omega
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
      rw [hc] at h2
      cases j with
      | succ j =>
        have : 0 < relsNestCount rs := (relsNest_pos rs).mpr ⟨j, r', by simpa using h2, k, p, h3⟩
        omega
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
        rw [hr] at h3
        cases k with
        | succ k =>
          have : 0 < selsNestCount ss := (selsNest_pos ss).mpr ⟨k, p, by simpa [NestSels] using h3⟩
          omega
        | zero =>
          exfalso
          rcases h3 with ⟨_, rfl⟩ | ⟨n, a, h, _⟩
          · exact hq rfl
          · simp at h

/-- The number of nesting selectors exceeds the exception exactly when one of them is not the allowed
    one (css.nesting.placement). -/
theorem nesting_iff (sel : List Cx) :
    cxsNestCount sel > (if nestException sel then 1 else 0) ↔ ∃ p, NestAt sel p ∧ ¬ Allowed sel p := by
  by_cases he : nestException sel = true
  · rw [ite_eq_left he]
    unfold nestException at he
    split at he
    · rename_i i j cb i' j' cb' ss' rs' cs' rs
      let a : List Cx := ⟨i', ⟨j', cb', .nest :: ss'⟩ :: rs'⟩ :: cs'
      have hcount : cxsNestCount [⟨i, ⟨j, cb, [.pc "global" (some a)]⟩ :: rs⟩] =
          1 + (selsNestCount ss' + relsNestCount rs' + cxsNestCount cs') + relsNestCount rs := by
        simp only [cxsNestCount, relsNestCount, selsNestCount, Simple.nestCount, a]; omega
      have hin := nest_not_first ⟨i', ⟨j', cb', .nest :: ss'⟩ :: rs'⟩ ⟨j', cb', .nest :: ss'⟩ ss' rs' cs' rfl rfl
      have hall : ∀ p, Allowed [⟨i, ⟨j, cb, [.pc "global" (some a)]⟩ :: rs⟩] p ↔ p = [(0, 0, 0), (0, 0, 0)] :=
        fun p => ⟨fun h => h.2, fun h => ⟨⟨_, _, _, _, _, rfl⟩, h⟩⟩
      show cxsNestCount [⟨i, ⟨j, cb, [.pc "global" (some a)]⟩ :: rs⟩] > 1 ↔ _
      rw [hcount]
      constructor
      · intro h
        by_cases h0 : 0 < relsNestCount rs
        · obtain ⟨m, r', h1, k, p, h⟩ := (relsNest_pos rs).mp h0
          refine ⟨(0, m + 1, k) :: p, (nestAt_iff _ _).mpr ⟨0, m + 1, k, p, _, r', rfl, rfl, by simpa using h1, h⟩, ?_⟩
          rw [hall]; simp
        · obtain ⟨q, h1, h2⟩ := hin.mp (by omega)
          refine ⟨(0, 0, 0) :: q, .arg rfl rfl rfl h1, ?_⟩
          rw [hall]; simpa using h2
      · rintro ⟨q, h, hq⟩
        rw [hall] at hq
        obtain ⟨m, l, k, p, c, r, rfl, h1, h2, h3⟩ := (nestAt_iff _ _).mp h
        cases m with
        | succ m => simp at h1
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
          cases l with
          | succ l =>
            have : 0 < relsNestCount rs := (relsNest_pos rs).mpr ⟨l, r, by simpa using h2, k, p, h3⟩
            omega
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
            cases k with
            | succ k => simp [NestSels] at h3
            | zero =>
              have h4 : NestAt a p := nestSels_pc.mp h3
              have := hin.mpr ⟨p, h4, fun h => hq (by rw [h])⟩
              omega
    · cases he
  · rw [ite_eq_right he]
    show 0 < cxsNestCount sel ↔ _
    rw [cxsNest_pos]
    constructor
    · rintro ⟨p, h⟩
      refine ⟨p, h, ?_⟩
      rintro ⟨⟨i, j, cb, a, rs, rfl⟩, rfl⟩
      apply he
      obtain ⟨m, l, k, p, c, r, h0, h1, h2, h3⟩ := (nestAt_iff _ _).mp h
      cases h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
      have h4 : NestAt a [(0, 0, 0)] := nestSels_pc.mp h3
      obtain ⟨m, l, k, p, c, r, h0, h1, h2, h3⟩ := (nestAt_iff _ _).mp h4
      cases h0
      match a, h1 with
      | ⟨_, rels⟩ :: _, h1 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
        match rels, h2 with
        | ⟨_, _, sels⟩ :: _, h2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
          rcases h3 with ⟨h3, -⟩ | ⟨n, b, -, h3⟩
          · match sels, h3 with
            | s :: _, h3 =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h3; subst h3
              rfl
          · cases h3
    · rintro ⟨p, h, _⟩; exact ⟨p, h⟩

/-! ## The errors of a rule -/

theorem mem_ite_singleton (x s : String) (b : Prop) [Decidable b] :
    x ∈ (if b then [s] else []) ↔ x = s ∧ b := by
  by_cases h : b <;> simp [h]

/-- The codes of a rule inside the rules `up` (sec-style-early-errors-list). -/
theorem mem_ruleErrs (x : String) (up : List (List Cx)) (sel : List Cx) (block : List Item) :
    x ∈ ruleErrs (parentInfo up) sel block ↔
      (∃ c ∈ sel, x ∈ cxOwnErrs (!up.isEmpty) false c) ∨
      (∃ c, ArgOf sel c ∧ x ∈ cxOwnErrs (!up.isEmpty) true c) ∨
      (∃ c ∈ sel, ∃ k r, c.rels[k]? = some r ∧ x ∈ bareGlobalErrs (!up.isEmpty) sel block c k r) ∨
      (x = "css_global_block_invalid_list" ∧ (∃ c ∈ sel, ∃ r ∈ c.rels, Starts r) ∧
        ∃ c ∈ sel, ∀ r ∈ c.rels, ¬ Starts r) ∨
      (x = "css_nesting_selector_invalid_placement" ∧ up = [] ∧ ∃ p, NestAt sel p ∧ ¬ Allowed sel p) ∨
      (x = "css_global_block_invalid_modifier_start" ∧ (∃ parent, up = [parent] ∧ LoneBlock parent) ∧
        ∃ p, NestAt sel p) := by
  unfold ruleErrs
  simp only [List.mem_append, parentInfo_isSome, mem_cxsErrs, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
  · simp only [List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨c, hc, r, k, h⟩; exact ⟨c, hc, k, r, h⟩
    · rintro ⟨c, hc, k, r, h⟩; exact ⟨c, hc, r, k, h⟩
  · have hm : listMixed sel = true ↔ (∃ c ∈ sel, ∃ r ∈ c.rels, Starts r) ∧
        ∃ c ∈ sel, ∀ r ∈ c.rels, ¬ Starts r := by
      simp only [listMixed, isGlobalBlockRule, Bool.and_eq_true, List.any_eq_true, starts_iff,
        Bool.not_eq_true', List.any_eq_false]
    split
    · rename_i h; rw [hm] at h; simp [h]
    · rename_i h; rw [hm] at h
      simp only [List.not_mem_nil, false_iff]; exact fun hx => h hx.2
  · have hn := nesting_iff sel
    cases up with
    | nil =>
      exact (mem_ite_singleton x _ _).trans ⟨fun h => ⟨h.1, rfl, hn.mp (of_decide_eq_true h.2)⟩,
        fun h => ⟨h.1, decide_eq_true (hn.mpr h.2.2)⟩⟩
    | cons p up => simp
  · cases up with
    | nil => simp [parentInfo]
    | cons p up =>
      simp only [parentInfo, Bool.not_not]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, cxsNest_pos, loneBlock_iff,
          List.isEmpty_iff] at h
        obtain ⟨⟨h1, rfl⟩, h2⟩ := h
        simp [h1, h2]
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, cxsNest_pos, loneBlock_iff,
          List.isEmpty_iff] at h
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨-, ⟨p', hu, hl⟩, hq⟩
        cases hu
        exact h ⟨⟨hq, rfl⟩, hl⟩

/-- The codes of a style sheet are those of its rules (sec-style-early-errors-list). -/
theorem mem_sheetErrors (x : String) (sheet : List Item) : x ∈ sheetErrors sheet ↔
    ∃ up sel block, InSheet sheet up sel block ∧ x ∈ ruleErrs (parentInfo up) sel block :=
  mem_itemsErrs x [] sheet

/-! ## The requirements -/

theorem isEmpty_false {α : Type} (l : List α) : (!l.isEmpty) = false ↔ l = [] := by cases l <;> simp

/-- **css.global-block.modifier-start and css.global-block.nested-modifier-start**: a style sheet has
    the error `css_global_block_invalid_modifier_start` if and only if, in a rule without a parent
    rule, the first relative selector of a complex selector starts a global block and has more than
    one simple selector, or a rule whose parent rule is a lone global block without a parent rule
    contains a nesting selector. -/
theorem modifier_start (sheet : List Item) :
    "css_global_block_invalid_modifier_start" ∈ sheetErrors sheet ↔
      ModifierStart sheet ∨ NestedStart sheet := by
  rw [mem_sheetErrors]
  constructor
  · rintro ⟨up, sel, block, hin, h⟩
    rw [mem_ruleErrs] at h
    rcases h with ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, hc, k, r, hk, h⟩ | h | h | ⟨-, ⟨parent, rfl, hl⟩, hn⟩
    · simp [mem_cxOwnErrs] at h
    · simp [mem_cxOwnErrs] at h
    · rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (List.mem_of_getElem? hk)] at h
      simp only [isEmpty_false, String.reduceEq, true_and, false_and, or_false] at h
      obtain ⟨hs, hl, rfl, rfl⟩ := h
      left
      refine ⟨sel, block, hin, c, hc, r, c.rels.tail, ?_, hs, hl⟩
      cases hr : c.rels with
      | nil => rw [hr] at hk; simp at hk
      | cons a l => rw [hr] at hk; simp at hk; simp [hk]
    · simp at h
    · simp at h
    · exact .inr ⟨parent, sel, block, hin, hl, hn⟩
  · rintro (⟨sel, block, hin, c, hc, r, rs, hr, hs, hl⟩ | ⟨parent, sel, block, hin, hl, hn⟩)
    · refine ⟨[], sel, block, hin, (mem_ruleErrs _ _ _ _).mpr (.inr (.inr (.inl ⟨c, hc, 0, r, by simp [hr], ?_⟩)))⟩
      rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (by simp [hr])]
      exact .inl ⟨rfl, hs, hl, rfl, rfl⟩
    · exact ⟨[parent], sel, block, hin, (mem_ruleErrs _ _ _ _).mpr
        (.inr (.inr (.inr (.inr (.inr ⟨rfl, ⟨parent, rfl, hl⟩, hn⟩)))))⟩

/-- The codes of bare `:global` that depend on one relative selector and not on the parent rule. -/
theorem bare_code (sheet : List Item) (x : String) (P : List Cx → List Item → Cx → Rel → Prop)
    (h1 : ∀ hp ia c, x ∉ cxOwnErrs hp ia c)
    (h2 : ∀ hp sel block c k r, r ∈ c.rels → (x ∈ bareGlobalErrs hp sel block c k r ↔ P sel block c r))
    (h3 : x ≠ "css_global_block_invalid_list") (h4 : x ≠ "css_nesting_selector_invalid_placement")
    (h5 : x ≠ "css_global_block_invalid_modifier_start") :
    x ∈ sheetErrors sheet ↔ ∃ up sel block, InSheet sheet up sel block ∧ ∃ c ∈ sel, ∃ r ∈ c.rels, P sel block c r := by
  rw [mem_sheetErrors]
  refine exists_congr fun up => exists_congr fun sel => exists_congr fun block => and_congr_right fun _ => ?_
  rw [mem_ruleErrs]
  simp only [h1, h3, h4, h5, and_false, false_and, exists_false, false_or, or_false]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k, r, hk, h⟩
    have hr := List.mem_of_getElem? hk
    exact ⟨r, hr, (h2 _ _ _ _ _ _ hr).mp h⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
    exact ⟨k, r, hk, (h2 _ _ _ _ _ _ hr).mpr h⟩

/-- **css.global-block.modifier**: a style sheet has the error `css_global_block_invalid_modifier` if
    and only if a relative selector of the selector list of a rule contains a bare `:global` and the
    first one is not its first simple selector. -/
theorem modifier (sheet : List Item) :
    "css_global_block_invalid_modifier" ∈ sheetErrors sheet ↔ Modifier sheet := by
  refine bare_code sheet "css_global_block_invalid_modifier" (fun _ _ _ r => ∃ pre post, r.sels = pre ++ .pc "global" none :: post ∧
    .pc "global" none ∉ pre ∧ pre ≠ []) ?_ ?_ (by decide) (by decide) (by decide)
  · intro hp ia c; simp [mem_cxOwnErrs]
  · intro hp sel block c k r hr
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp

/-- **css.global-block.combinator**: a style sheet has the error `css_global_block_invalid_combinator`
    if and only if a relative selector of the selector list of a rule starts a global block with the
    combinator `>`, `+`, `~` or `||`. -/
theorem block_combinator (sheet : List Item) :
    "css_global_block_invalid_combinator" ∈ sheetErrors sheet ↔ BlockCombinator sheet := by
  refine bare_code sheet "css_global_block_invalid_combinator" (fun _ _ _ r => Starts r ∧ (r.comb = some .child ∨ r.comb = some .next ∨
    r.comb = some .sub ∨ r.comb = some .column)) ?_ ?_ (by decide) (by decide) (by decide)
  · intro hp ia c; simp [mem_cxOwnErrs]
  · intro hp sel block c k r hr
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp

theorem lone_rel {c : Cx} (h : Lone c) : ∃ r, r ∈ c.rels := by
  obtain ⟨r, h, _⟩ := h; exact ⟨r, by simp [h]⟩

/-- **css.global-block.declaration**: a style sheet has the error `css_global_block_invalid_declaration`
    if and only if the block of a lone global block contains a declaration. -/
theorem lone_declaration (sheet : List Item) :
    "css_global_block_invalid_declaration" ∈ sheetErrors sheet ↔ LoneDeclaration sheet := by
  rw [bare_code sheet "css_global_block_invalid_declaration" (fun sel block c _ => Lone c ∧ sel.length = 1 ∧ ∃ p v, .decl p v ∈ block)
    (by intro hp ia c; simp [mem_cxOwnErrs])
    (by intro hp sel block c k r hr; rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp)
    (by simp) (by simp) (by simp)]
  refine exists_congr fun up => exists_congr fun sel => exists_congr fun block => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc, _, _, hl, h1, hd⟩
    obtain ⟨c', rfl⟩ := List.length_eq_one_iff.mp h1
    have : c = c' := by simpa using hc
    subst this
    exact ⟨⟨c, rfl, hl⟩, hd⟩
  · rintro ⟨⟨c, rfl, hl⟩, hd⟩
    obtain ⟨r, hr⟩ := lone_rel hl
    exact ⟨c, by simp, r, hr, hl, rfl, hd⟩

/-- **css.global-block.list and css.global-block.list-mixed**: a style sheet has the error
    `css_global_block_invalid_list` if and only if a selector list with more than one complex selector
    has a lone `:global`, or a selector list has a relative selector that starts a global block and a
    complex selector without one. -/
theorem block_list (sheet : List Item) :
    "css_global_block_invalid_list" ∈ sheetErrors sheet ↔ LoneInList sheet ∨ MixedList sheet := by
  rw [mem_sheetErrors]
  constructor
  · rintro ⟨up, sel, block, hin, h⟩
    rw [mem_ruleErrs] at h
    rcases h with ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, hc, k, r, hk, h⟩ | ⟨-, h⟩ | h | h
    · simp [mem_cxOwnErrs] at h
    · simp [mem_cxOwnErrs] at h
    · rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (List.mem_of_getElem? hk)] at h
      simp only [String.reduceEq, true_and, false_and, or_false, false_or] at h
      exact .inl ⟨up, sel, block, hin, h.2, c, hc, h.1⟩
    · exact .inr ⟨up, sel, block, hin, h⟩
    · simp at h
    · simp at h
  · rintro (⟨up, sel, block, hin, hl, c, hc, h⟩ | ⟨up, sel, block, hin, h⟩)
    · obtain ⟨r, hr⟩ := lone_rel h
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
      refine ⟨up, sel, block, hin, (mem_ruleErrs _ _ _ _).mpr (.inr (.inr (.inl ⟨c, hc, k, r, hk, ?_⟩)))⟩
      rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]
      exact .inr (.inr (.inl ⟨rfl, h, hl⟩))
    · exact ⟨up, sel, block, hin, (mem_ruleErrs _ _ _ _).mpr (.inr (.inr (.inr (.inl ⟨rfl, h⟩))))⟩

/-- The codes of complex selectors that depend neither on the parent rule nor on the place. -/
theorem own_code (sheet : List Item) (x : String) (P : Cx → Prop)
    (h1 : ∀ hp ia c, x ∈ cxOwnErrs hp ia c ↔ P c)
    (h2 : ∀ hp sel block c k r, r ∈ c.rels → x ∉ bareGlobalErrs hp sel block c k r)
    (h3 : x ≠ "css_global_block_invalid_list") (h4 : x ≠ "css_nesting_selector_invalid_placement")
    (h5 : x ≠ "css_global_block_invalid_modifier_start") :
    x ∈ sheetErrors sheet ↔ ∃ up sel block, InSheet sheet up sel block ∧ ∃ c, Examined sel c ∧ P c := by
  rw [mem_sheetErrors]
  refine exists_congr fun up => exists_congr fun sel => exists_congr fun block => and_congr_right fun _ => ?_
  rw [mem_ruleErrs]
  have hb : ¬ ∃ c ∈ sel, ∃ k r, c.rels[k]? = some r ∧ x ∈ bareGlobalErrs (!up.isEmpty) sel block c k r := by
    rintro ⟨c, _, k, r, hk, h⟩; exact h2 _ _ _ _ _ _ (List.mem_of_getElem? hk) h
  simp only [h1, h3, h4, h5, hb, false_and, or_false, Examined, or_and_right, exists_or]

/-- **css.global-block.placement**: a style sheet has the error `css_global_block_invalid_placement` if
    and only if the first relative selector that satisfies IsGlobalRelativeSelector, in a complex
    selector in pseudo-class arguments at any depth, starts with a bare `:global`. -/
theorem block_placement (sheet : List Item) :
    "css_global_block_invalid_placement" ∈ sheetErrors sheet ↔ BlockPlacement sheet := by
  rw [mem_sheetErrors]
  refine exists_congr fun up => exists_congr fun sel => exists_congr fun block => and_congr_right fun _ => ?_
  rw [mem_ruleErrs]
  have hb : ¬ ∃ c ∈ sel, ∃ k r, c.rels[k]? = some r ∧
      "css_global_block_invalid_placement" ∈ bareGlobalErrs (!up.isEmpty) sel block c k r := by
    rintro ⟨c, _, k, r, hk, h⟩
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (List.mem_of_getElem? hk)] at h
    simp at h
  simp only [hb, mem_cxOwnErrs]
  simp

/-- **css.global.placement**: a style sheet has the error `css_global_invalid_placement` if and only
    if, in a complex selector at the top level or in pseudo-class arguments, the first relative
    selector that satisfies IsGlobalRelativeSelector has arguments, is neither the first nor the last
    one, and is followed by one that does not satisfy IsGlobalRelativeSelector. -/
theorem global_placement (sheet : List Item) :
    "css_global_invalid_placement" ∈ sheetErrors sheet ↔ GlobalPlacement sheet := by
  refine own_code sheet _ _ ?_ ?_ (by decide) (by decide) (by decide)
  · intro hp ia c; simp [mem_cxOwnErrs]
  · intro hp sel block c k r hr
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp

/-- **css.global.selector-list**: a style sheet has the error `css_global_invalid_selector_list` if and
    only if a `:global(...)` whose arguments begin with a type selector is not the first simple
    selector of its relative selector. -/
theorem global_selector_list (sheet : List Item) :
    "css_global_invalid_selector_list" ∈ sheetErrors sheet ↔ TypeNotFirst sheet := by
  refine own_code sheet _ _ ?_ ?_ (by decide) (by decide) (by decide)
  · intro hp ia c
    simp only [mem_cxOwnErrs, String.reduceEq, true_and, false_and, or_false, false_or]
    refine exists_congr fun r => and_congr_right fun _ => exists_congr fun k => ?_
    constructor
    · rintro ⟨a, h1, h2, c', cs, r', rs, n, ns, ss, rfl, h⟩
      exact ⟨_, h1, h2, c', cs, r', rs, n, ns, ss, rfl, h⟩
    · rintro ⟨a, h1, h2, c', cs, r', rs, n, ns, ss, rfl, h⟩
      exact ⟨_, h1, h2, c', cs, r', rs, n, ns, ss, rfl, h⟩
  · intro hp sel block c k r hr
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp

/-- **css.global.type-after**: a style sheet has the error `css_type_selector_invalid_placement` if and
    only if a type selector immediately follows a `:global` pseudo-class, with or without arguments. -/
theorem type_after (sheet : List Item) :
    "css_type_selector_invalid_placement" ∈ sheetErrors sheet ↔ TypeAfter sheet := by
  refine own_code sheet _ _ ?_ ?_ (by decide) (by decide) (by decide)
  · intro hp ia c
    simp [mem_cxOwnErrs]
  · intro hp sel block c k r hr
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp

/-- **css.global.selector**: a style sheet has the error `css_global_invalid_selector` if and only if a
    `:global(...)` with more than one complex selector in its arguments is not the whole complex
    selector. -/
theorem global_selector (sheet : List Item) :
    "css_global_invalid_selector" ∈ sheetErrors sheet ↔ SeveralArguments sheet := by
  refine own_code sheet _ _ ?_ ?_ (by decide) (by decide) (by decide)
  · intro hp ia c
    simp only [mem_cxOwnErrs, String.reduceEq, true_and, false_and, or_false, false_or]
    refine exists_congr fun r => and_congr_right fun _ => exists_congr fun k => ?_
    constructor
    · rintro ⟨a, h1, l, rfl, h⟩; exact ⟨l, h1, h⟩
    · rintro ⟨l, h1, h⟩; exact ⟨_, h1, l, rfl, h⟩
  · intro hp sel block c k r hr
    rw [mem_bareGlobalErrs _ _ _ _ _ _ _ hr]; simp

/-- **css.nesting.placement**: a style sheet has the error `css_nesting_selector_invalid_placement` if
    and only if a nesting selector occurs, at any depth in pseudo-class arguments, in a rule without a
    parent rule, and it is not the one at the start of the arguments of a `:global(...)` that is alone
    in the first relative selector of the only complex selector of the rule. -/
theorem nesting_placement (sheet : List Item) :
    "css_nesting_selector_invalid_placement" ∈ sheetErrors sheet ↔ NestingPlacement sheet := by
  rw [mem_sheetErrors]
  constructor
  · rintro ⟨up, sel, block, hin, h⟩
    rw [mem_ruleErrs] at h
    rcases h with ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, hc, k, r, hk, h⟩ | h | ⟨-, rfl, h⟩ | h
    · simp [mem_cxOwnErrs] at h
    · simp [mem_cxOwnErrs] at h
    · rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (List.mem_of_getElem? hk)] at h
      simp at h
    · simp at h
    · exact ⟨sel, block, hin, h⟩
    · simp at h
  · rintro ⟨sel, block, hin, h⟩
    exact ⟨[], sel, block, hin, (mem_ruleErrs _ _ _ _).mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, h⟩)))))⟩

/-- **css.selector.leading-combinator**: a style sheet has the error `css_selector_invalid` if and only
    if a complex selector of the selector list of a rule without a parent rule begins with a
    combinator. -/
theorem leading_combinator (sheet : List Item) :
    "css_selector_invalid" ∈ sheetErrors sheet ↔ LeadingCombinator sheet := by
  rw [mem_sheetErrors]
  constructor
  · rintro ⟨up, sel, block, hin, h⟩
    rw [mem_ruleErrs] at h
    rcases h with ⟨c, hc, h⟩ | ⟨c, _, h⟩ | ⟨c, hc, k, r, hk, h⟩ | h | h | h
    · simp only [mem_cxOwnErrs, isEmpty_false, reduceCtorEq, String.reduceEq, true_and, false_and,
        and_false, exists_false, or_false, false_or] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨sel, block, hin, c, hc, h⟩
    · simp [mem_cxOwnErrs] at h
    · rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (List.mem_of_getElem? hk)] at h
      simp at h
    · simp at h
    · simp at h
    · simp at h
  · rintro ⟨sel, block, hin, c, hc, h⟩
    refine ⟨[], sel, block, hin, (mem_ruleErrs _ _ _ _).mpr (.inl ⟨c, hc, ?_⟩)⟩
    rw [mem_cxOwnErrs]
    exact .inr (.inr (.inr ⟨rfl, rfl, rfl, h⟩))

/-- The codes of the early errors of style sheets (sec-style-early-errors-list). -/
def codes : List String :=
  ["css_global_block_invalid_modifier_start", "css_global_block_invalid_modifier",
   "css_global_block_invalid_combinator", "css_global_block_invalid_list",
   "css_global_block_invalid_declaration", "css_global_block_invalid_placement",
   "css_global_invalid_placement", "css_global_invalid_selector_list",
   "css_type_selector_invalid_placement", "css_global_invalid_selector",
   "css_nesting_selector_invalid_placement", "css_selector_invalid"]

/-- `sheetErrors` gives no other code than those of the requirements. -/
theorem codes_complete (sheet : List Item) : ∀ x ∈ sheetErrors sheet, x ∈ codes := by
  intro x h
  obtain ⟨up, sel, block, -, h⟩ := (mem_sheetErrors x sheet).mp h
  rw [mem_ruleErrs] at h
  have own : ∀ hp ia c, x ∈ cxOwnErrs hp ia c → x ∈ codes := by
    intro hp ia c h
    rw [mem_cxOwnErrs] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, _⟩ <;> decide
  rcases h with ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, hc, k, r, hk, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact own _ _ _ h
  · exact own _ _ _ h
  · rw [mem_bareGlobalErrs _ _ _ _ _ _ _ (List.mem_of_getElem? hk)] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  all_goals decide

/-- **Acceptance**: a style sheet has no early error exactly when it satisfies none of the conditions of
    the requirements, so everything that they do not name is allowed (sec-style-early-errors-list). -/
theorem no_error_iff (sheet : List Item) : sheetErrors sheet = [] ↔
    ¬ ModifierStart sheet ∧ ¬ NestedStart sheet ∧ ¬ Modifier sheet ∧ ¬ BlockCombinator sheet ∧
    ¬ LoneInList sheet ∧ ¬ MixedList sheet ∧ ¬ LoneDeclaration sheet ∧ ¬ BlockPlacement sheet ∧
    ¬ GlobalPlacement sheet ∧ ¬ TypeNotFirst sheet ∧ ¬ TypeAfter sheet ∧ ¬ SeveralArguments sheet ∧
    ¬ NestingPlacement sheet ∧ ¬ LeadingCombinator sheet := by
  have hc := codes_complete sheet
  have h : sheetErrors sheet = [] ↔ ∀ x ∈ codes, x ∉ sheetErrors sheet := by
    constructor
    · intro h x _; simp [h]
    · intro h
      exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => h x (hc x hx) hx
  rw [h]
  simp only [codes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    modifier_start, modifier, block_combinator, block_list, lone_declaration, block_placement,
    global_placement, global_selector_list, type_after, global_selector, nesting_placement,
    leading_combinator, not_or, and_assoc]

end SvelteStyle.Pkg17Styling03
