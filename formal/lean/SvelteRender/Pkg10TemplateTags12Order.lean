/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the order in which the tags of a fragment are evaluated
  (decl.const-order).

  * `Vis`, `VisL`: LegacyTagOrder (sec-legacytagorder) as a relation, without a bound for the nesting of the visits;
  * `legacyOrder_sound`, `legacyOrder_total`: the function that the executable runs gives the result of that relation, and
    it gives a result unless there is a cycle;
  * `vis_perm`, `vis_refs`, `vis_decl_order`, `vis_keeps`: every tag once; a const tag after the const tags that its
    initializer references; declaration tags in source order; and a declaration tag before the tags that follow it,
    except those that a const tag before it references.
-/
import SvelteRender.Pkg10TemplateTags12

namespace SvelteRender.Pkg10TemplateTags12

set_option autoImplicit false

mutual
/-- The abstract closure Visit (sec-legacytagorder step 2): `Vis tags res i res'` if Visit(tag number `i`) changes the
    result from `res` to `res'`. -/
inductive Vis (tags : List Tg) : List Nat → Nat → List Nat → Prop
  | done {res : List Nat} {i : Nat} : i ∈ res → Vis tags res i res
  | visit {res res' : List Nat} {i : Nat} : i ∉ res → VisL tags res (tagDeps tags i) res' → Vis tags res i (res' ++ [i])
/-- Visit for each tag of a list, in order. -/
inductive VisL (tags : List Tg) : List Nat → List Nat → List Nat → Prop
  | nil {res : List Nat} : VisL tags res [] res
  | cons {res r1 r2 : List Nat} {i : Nat} {is : List Nat} : Vis tags res i r1 → VisL tags r1 is r2 →
      VisL tags res (i :: is) r2
end

mutual
theorem visit_sound {tags : List Tg} : ∀ (n : Nat) (res : List Nat) (i : Nat) (r : List Nat),
    visit tags n res i = some r → Vis tags res i r
  | 0, _, _, _, h => by unfold visit at h; cases h
  | n + 1, res, i, r, h => by
    unfold visit at h
    split at h
    · next hi => cases h; exact .done hi
    · next hi =>
      obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .visit hi (visitL_sound n res _ r' h1)
theorem visitL_sound {tags : List Tg} : ∀ (n : Nat) (res is r : List Nat), visitL tags n res is = some r →
    VisL tags res is r
  | 0, res, [], r, h => by unfold visitL at h; cases h; exact .nil
  | n + 1, res, [], r, h => by unfold visitL at h; cases h; exact .nil
  | 0, _, _ :: _, _, h => by unfold visitL at h; cases h
  | n + 1, res, i :: is, r, h => by
    unfold visitL at h
    split at h
    · next r1 h1 => exact .cons (visit_sound n res i r1 h1) (visitL_sound n r1 is r h)
    · cases h
end

theorem visitAll_sound {tags : List Tg} {n : Nat} : ∀ (is res r : List Nat), visitAll tags n res is = some r →
    VisL tags res is r
  | [], res, r, h => by unfold visitAll at h; cases h; exact .nil
  | i :: is, res, r, h => by
    unfold visitAll at h
    split at h
    · next r1 h1 => exact .cons (visit_sound n res i r1 h1) (visitAll_sound is r1 r h)
    · cases h

/-- What the executable computes is LegacyTagOrder (sec-legacytagorder): Visit for each tag in source order, starting
    with the empty list. -/
theorem legacyOrder_sound {tags : List Tg} {l : List Nat} (h : legacyOrder tags = some l) :
    VisL tags [] (List.range tags.length) l := visitAll_sound _ _ _ h

/-! ## A result exists unless there is a cycle -/

/-- The references between the const tags have no cycle (const.cycle): the tags have ranks, at most their number, which
    a reference lowers. -/
def Acyclic (tags : List Tg) : Prop :=
  ∃ rk : Nat → Nat, (∀ i j, j ∈ tagDeps tags i → rk j < rk i) ∧ ∀ i, rk i ≤ tags.length

theorem fold_ge (f : Nat → Nat) : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl (fun n i => n + f i) n
  | [], n => Nat.le_refl n
  | i :: l, n => by simp only [List.foldl_cons]; have := fold_ge f l (n + f i); omega

theorem fold_mem (f : Nat → Nat) : ∀ (l : List Nat) (n i : Nat), i ∈ l → n + f i ≤ l.foldl (fun n i => n + f i) n
  | j :: l, n, i, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact fold_ge f l _
    · have := fold_mem f l (n + f j) i h; omega

theorem visit_total {tags : List Tg} {rk : Nat → Nat} (hr : ∀ i j, j ∈ tagDeps tags i → rk j < rk i) {D : Nat}
    (hD : ∀ i, (tagDeps tags i).length ≤ D) : ∀ (k i : Nat) (n : Nat) (res : List Nat), rk i ≤ k →
    (k + 1) * (D + 2) ≤ n → ∃ r, visit tags n res i = some r := by
  intro k
  induction k with
  | zero =>
    intro i n res hi hn
    have he : tagDeps tags i = [] := List.eq_nil_iff_forall_not_mem.2 fun j hj => by have := hr i j hj; omega
    cases n with
    | zero => simp at hn
    | succ n =>
      unfold visit
      split
      · exact ⟨_, rfl⟩
      · rw [he]; exact ⟨res ++ [i], by cases n <;> rfl⟩
  | succ k ih =>
    intro i n res hi hn
    cases n with
    | zero => have : (k + 1 + 1) * (D + 2) = (k + 1) * (D + 2) + (D + 2) := Nat.succ_mul (k + 1) (D + 2); omega
    | succ n =>
      unfold visit
      split
      · exact ⟨_, rfl⟩
      · have go : ∀ (is : List Nat) (m : Nat) (res : List Nat), (∀ j ∈ is, rk j ≤ k) →
            is.length + (k + 1) * (D + 2) ≤ m → ∃ r, visitL tags m res is = some r := by
          intro is
          induction is with
          | nil => intro m res _ _; exact ⟨res, by cases m <;> rfl⟩
          | cons j is ih2 =>
            intro m res h1 h2
            simp only [List.length_cons] at h2
            cases m with
            | zero => omega
            | succ m =>
              obtain ⟨r1, e1⟩ := ih j m res (h1 j (by simp)) (by omega)
              obtain ⟨r2, e2⟩ := ih2 m r1 (fun j' h => h1 j' (List.mem_cons_of_mem _ h)) (by omega)
              exact ⟨r2, by unfold visitL; rw [e1]; exact e2⟩
        obtain ⟨r, e⟩ := go (tagDeps tags i) n res (fun j hj => by have := hr i j hj; omega) (by
          have := hD i
          have : (k + 1 + 1) * (D + 2) = (k + 1) * (D + 2) + (D + 2) := Nat.succ_mul (k + 1) (D + 2)
          omega)
        exact ⟨r ++ [i], by rw [e]; rfl⟩

/-- Without a cycle LegacyTagOrder has a result (sec-legacytagorder: "Because cycles are rejected, Visit
    terminates"). -/
theorem legacyOrder_total {tags : List Tg} (h : Acyclic tags) : ∃ l, legacyOrder tags = some l := by
  obtain ⟨rk, h1, h2⟩ := h
  let T := (List.range tags.length).foldl (fun n i => n + (tagDeps tags i).length) 2
  have hD : ∀ i, (tagDeps tags i).length ≤ T - 2 := by
    intro i
    by_cases hi : i < tags.length
    · have := fold_mem (fun i => (tagDeps tags i).length) (List.range tags.length) 2 i (List.mem_range.2 hi)
      show _ ≤ (List.range tags.length).foldl _ 2 - 2
      omega
    · have : tagDeps tags i = [] := by
        unfold tagDeps; rw [List.getElem?_eq_none (by omega)]
      rw [this]; exact Nat.zero_le _
  have hT : T - 2 + 2 = T := by
    have : 2 ≤ T := fold_ge (fun i => (tagDeps tags i).length) (List.range tags.length) 2
    omega
  have key : ∀ (is res : List Nat), ∃ r, visitAll tags (bound tags) res is = some r := by
    intro is
    induction is with
    | nil => intro res; exact ⟨res, rfl⟩
    | cons i is ih =>
      intro res
      obtain ⟨r1, e1⟩ := visit_total h1 hD tags.length i (bound tags) res (h2 i) (by
        rw [hT]; exact Nat.le_refl _)
      obtain ⟨r2, e2⟩ := ih r1
      exact ⟨r2, by unfold visitAll; rw [e1]; exact e2⟩
  exact key _ _

/-! ## Properties of the order -/

/-- `j` is `i`, or follows from `i` by references of initializers of const tags. -/
inductive Reaches (tags : List Tg) (i : Nat) : Nat → Prop
  | refl : Reaches tags i i
  | step {j k : Nat} : Reaches tags i j → k ∈ tagDeps tags j → Reaches tags i k

theorem Reaches.head {tags : List Tg} {i j k : Nat} (h : j ∈ tagDeps tags i) (r : Reaches tags j k) :
    Reaches tags i k := by
  induction r with
  | refl => exact .step .refl h
  | step _ h2 ih => exact .step ih h2

theorem Reaches.rank {tags : List Tg} {rk : Nat → Nat} (hr : ∀ i j, j ∈ tagDeps tags i → rk j < rk i) {i j : Nat}
    (r : Reaches tags i j) : rk j ≤ rk i := by
  induction r with
  | refl => exact Nat.le_refl _
  | step _ h ih => have := hr _ _ h; omega

/-- What visits do to a result that has every tag once, each after the ones that it references. -/
structure Grown (tags : List Tg) (res : List Nat) (is : List Nat) (res' : List Nat) : Prop where
  ext : ∃ l, res' = res ++ l ∧ ∀ j ∈ l, ∃ i ∈ is, Reaches tags i j
  mem : ∀ i ∈ is, i ∈ res'
  nodup : Acyclic tags → res.Nodup → res'.Nodup
  refs : (∀ a i b, res = a ++ i :: b → ∀ j ∈ tagDeps tags i, j ∈ a) →
    ∀ a i b, res' = a ++ i :: b → ∀ j ∈ tagDeps tags i, j ∈ a

theorem snoc_split {l a b : List Nat} {x i : Nat} (h : l ++ [x] = a ++ i :: b) :
    (∃ b', b = b' ++ [x] ∧ l = a ++ i :: b') ∨ (b = [] ∧ i = x ∧ l = a) := by
  rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact .inr ⟨rfl, this.2.symm, this.1⟩
  · have h : l ++ [x] = (a ++ i :: b') ++ [y] := by rw [h]; simp
    have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact .inl ⟨b', by rw [this.2]; simp, this.1⟩

mutual
theorem vis_grown {tags : List Tg} : ∀ {res : List Nat} {i : Nat} {res' : List Nat}, Vis tags res i res' →
    Grown tags res [i] res'
  | _, _, _, .done h => ⟨⟨[], by simp, by simp⟩, by simpa using h, fun _ => id, id⟩
  | res, i, _, .visit (res' := r) h1 h2 => by
    have g := visL_grown h2
    obtain ⟨l, e, hl⟩ := g.ext
    refine ⟨⟨l ++ [i], by rw [e]; simp, ?_⟩, by simp, fun ha hn => ?_, fun hr a x b hs j hj => ?_⟩
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨k, k1, k2⟩ := hl j hj
        exact ⟨i, by simp, .head k1 k2⟩
      · cases List.mem_singleton.1 hj; exact ⟨i, by simp, .refl⟩
    · by_cases hi : i ∈ r
      · rw [e] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact absurd hi h1
        · obtain ⟨k, k1, k2⟩ := hl i hi
          obtain ⟨rk, r1, -⟩ := ha
          have := k2.rank r1
          have := r1 i k k1
          omega
      · rw [List.nodup_append]
        exact ⟨g.nodup ha hn, by simp, fun a ha b hb => by
          cases List.mem_singleton.1 hb; intro e; exact hi (e ▸ ha)⟩
    · rcases snoc_split hs with ⟨b', rfl, hr'⟩ | ⟨rfl, rfl, hr'⟩
      · exact g.refs hr a x b' hr' j hj
      · rw [← hr']; exact g.mem j hj
theorem visL_grown {tags : List Tg} : ∀ {res is res' : List Nat}, VisL tags res is res' → Grown tags res is res'
  | _, _, _, .nil => ⟨⟨[], by simp, by simp⟩, by simp, fun _ => id, id⟩
  | _, _, _, .cons h1 h2 => by
    have g1 := vis_grown h1
    have g2 := visL_grown h2
    obtain ⟨l1, e1, k1⟩ := g1.ext
    obtain ⟨l2, e2, k2⟩ := g2.ext
    refine ⟨⟨l1 ++ l2, by rw [e2, e1]; simp, ?_⟩, ?_, fun ha h => g2.nodup ha (g1.nodup ha h), fun h => g2.refs (g1.refs h)⟩
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨i, h, r⟩ := k1 j hj
        cases List.mem_singleton.1 h; exact ⟨_, by simp, r⟩
      · obtain ⟨i, h, r⟩ := k2 j hj
        exact ⟨i, List.mem_cons_of_mem _ h, r⟩
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [e2]; exact List.mem_append_left _ (g1.mem _ (by simp))
      · exact g2.mem i hi
end

/-- **LegacyTagOrder has every tag once** (decl.const-order). -/
theorem vis_perm {tags : List Tg} {l : List Nat} (ha : Acyclic tags) (h : legacyOrder tags = some l) :
    l.Nodup ∧ ∀ i, i ∈ l ↔ i < tags.length := by
  have g := visL_grown (legacyOrder_sound h)
  refine ⟨g.nodup ha (by simp), fun i => ⟨fun hi => ?_, fun hi => g.mem i (List.mem_range.2 hi)⟩⟩
  obtain ⟨m, e, k⟩ := g.ext
  rw [e, List.nil_append] at hi
  obtain ⟨j, h1, h2⟩ := k i hi
  cases h2 with
  | refl => exact List.mem_range.1 h1
  | step _ h3 =>
    unfold tagDeps at h3
    split at h3
    · obtain ⟨x, _, h4⟩ := List.mem_filterMap.1 h3
      exact (List.findIdx?_eq_some_iff_getElem.1 h4).1
    · cases h3

/-- **A const tag comes after the const tags that its initializer references** (decl.const-order). -/
theorem vis_refs {tags : List Tg} {l : List Nat} (h : legacyOrder tags = some l) {a b : List Nat} {i j : Nat}
    (hl : l = a ++ i :: b) (hj : j ∈ tagDeps tags i) : j ∈ a :=
  (visL_grown (legacyOrder_sound h)).refs (fun a i b h => by simp at h) a i b hl j hj

theorem visL_append {tags : List Tg} : ∀ {is js res r : List Nat}, VisL tags res (is ++ js) r →
    ∃ m, VisL tags res is m ∧ VisL tags m js r
  | [], _, _, _, h => ⟨_, .nil, h⟩
  | _ :: _, _, _, _, .cons h1 h2 => by
    obtain ⟨m, k1, k2⟩ := visL_append h2
    exact ⟨m, .cons h1 k1, k2⟩

/-- The tag number `i` is a declaration tag. -/
def IsDecl (tags : List Tg) (i : Nat) : Prop := ∃ ds, tags[i]? = some (.decl ds)

/-- No const tag references a declaration tag for the order. -/
theorem deps_const {tags : List Tg} {i j : Nat} (h : j ∈ tagDeps tags i) : ¬ IsDecl tags j := by
  unfold tagDeps at h
  split at h
  · obtain ⟨x, _, h4⟩ := List.mem_filterMap.1 h
    obtain ⟨h5, h6, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h4
    rintro ⟨ds, h7⟩
    rw [List.getElem?_eq_getElem h5] at h7
    cases h7' : tags[j] with
    | const _ _ _ => rw [h7'] at h7; cases h7
    | decl _ => rw [h7'] at h6; cases h6
  · cases h

/-- **A declaration tag is evaluated before the tags that follow it** (decl.const-order): in the order of
    LegacyTagOrder, the tag number `j` comes after the declaration tag number `i < j`, unless a tag before number `i`
    references `j`, directly or by the references of other const tags. So a const tag can read the declaration tags
    that precede it. -/
theorem vis_keeps {tags : List Tg} {l : List Nat} (h : legacyOrder tags = some l) {i j : Nat} (hi : IsDecl tags i)
    (hij : i < j) (hj : j < tags.length) (hr : ∀ k, k < i → ¬ Reaches tags k j) :
    ∃ a b, l = a ++ i :: b ∧ j ∈ b ∧ j ∉ a := by
  have hs := legacyOrder_sound h
  have e : List.range tags.length = List.range i ++ i :: (List.range' (i + 1) (tags.length - (i + 1))) := by
    rw [List.range_eq_range', List.range_eq_range']
    have : tags.length = i + (1 + (tags.length - (i + 1))) := by omega
    rw [show List.range' 0 tags.length = List.range' 0 (i + (1 + (tags.length - (i + 1)))) by rw [← this],
      ← List.range'_append_1, ← List.range'_append_1]
    simp
  rw [e] at hs
  obtain ⟨m, h1, h2⟩ := visL_append hs
  have g1 := visL_grown h1
  obtain ⟨l1, e1, k1⟩ := g1.ext
  rw [List.nil_append] at e1
  subst e1
  have him : i ∉ m := fun hm => by
    obtain ⟨k, q1, q2⟩ := k1 i hm
    cases q2 with
    | refl => exact absurd (List.mem_range.1 q1) (by omega)
    | step _ q3 => exact deps_const q3 hi
  have hjm : j ∉ m := fun hm => by
    obtain ⟨k, q1, q2⟩ := k1 j hm
    exact hr k (List.mem_range.1 q1) q2
  cases h2 with
  | cons h3 h4 =>
    cases h3 with
    | done h5 => exact absurd h5 him
    | visit h5 h6 =>
      obtain ⟨ds, hi⟩ := hi
      rw [show tagDeps tags i = [] by unfold tagDeps; rw [hi]] at h6
      cases h6
      have g := visL_grown h4
      obtain ⟨b, e2, _⟩ := g.ext
      refine ⟨m, b, by rw [e2]; simp, ?_, hjm⟩
      have := g.mem j (List.mem_range'_1.2 ⟨by omega, by omega⟩)
      rw [e2] at this
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with (h | h) | h
      · exact absurd h hjm
      · omega
      · exact h

/-- **Declaration tags are evaluated in source order** (decl.const-order), in legacy mode, too. -/
theorem vis_decl_order {tags : List Tg} {l : List Nat} (h : legacyOrder tags = some l) {i j : Nat}
    (hi : IsDecl tags i) (hj : IsDecl tags j) (hij : i < j) : ∃ a b, l = a ++ i :: b ∧ j ∈ b ∧ j ∉ a := by
  obtain ⟨ds, hj'⟩ := hj
  have : j < tags.length := by
    rcases Nat.lt_or_ge j tags.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj'; cases hj'
  refine vis_keeps h hi hij this fun k hk r => ?_
  cases r with
  | refl => omega
  | step _ h3 => exact deps_const h3 ⟨ds, hj'⟩

end SvelteRender.Pkg10TemplateTags12
