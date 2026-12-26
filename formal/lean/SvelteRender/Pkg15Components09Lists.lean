/-
  Annex D.6 (SvelteRender), package 15-components-09: the lists of child nodes: insertions before a node, and
  what happens to the nodes of one root when the others change.
-/
import SvelteRender.Pkg15Components09
import SvelteRender.Pkg15Components08World

namespace SvelteRender.Pkg15Components09

open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Eff Sub Blk World Ev St Made nodesS nodesSL nodesEL nodesE)

/-! ## Insertions -/

theorem insertBefore_at {x a : Nd} : ∀ {pre : List Nd} (post : List Nd), a ∉ pre →
    insertBefore x a (pre ++ a :: post) = pre ++ x :: a :: post
  | [], post, _ => by simp [insertBefore]
  | y :: ys, post, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, insertBefore, ite_eq_right (Ne.symm h.1), insertBefore_at post h.2]

/-- A fragment that is inserted before `a` stands directly before `a`, in its order. -/
theorem insertAll_at {a : Nd} : ∀ (L : List Nd) {pre : List Nd} (post : List Nd), a ∉ pre → a ∉ L →
    insertAll L a (pre ++ a :: post) = pre ++ L ++ a :: post
  | [], pre, post, _, _ => by simp [insertAll]
  | x :: xs, pre, post, h, hl => by
    simp only [List.mem_cons, not_or] at hl
    have := insertAll_at xs (pre := pre ++ [x]) post (by simp [h, hl.1]) hl.2
    simp only [insertAll, List.foldl_cons, insertBefore_at post h] at this ⊢
    rw [show pre ++ x :: a :: post = pre ++ [x] ++ a :: post by simp, this]
    simp

/-- The first occurrence of a child node. -/
theorem split_first {a : Nd} : ∀ {c : List Nd}, a ∈ c → ∃ pre post, c = pre ++ a :: post ∧ a ∉ pre
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : y = a
    · exact ⟨[], ys, by rw [hy]; rfl, by simp⟩
    · obtain ⟨pre, post, h1, h2⟩ := split_first ((List.mem_cons.mp h).resolve_left (Ne.symm hy))
      exact ⟨y :: pre, post, by rw [h1]; rfl, by simp [Ne.symm hy, h2]⟩

theorem mem_insertBefore {x a y : Nd} : ∀ {c : List Nd}, y ∈ insertBefore x a c ↔ y = x ∨ y ∈ c
  | [] => by simp [insertBefore]
  | z :: zs => by
    unfold insertBefore
    split
    · simp
    · simp only [List.mem_cons, mem_insertBefore (c := zs)]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)

theorem mem_insertAll {a y : Nd} : ∀ {L c : List Nd}, y ∈ insertAll L a c ↔ y ∈ L ∨ y ∈ c
  | [], c => by simp [insertAll]
  | x :: xs, c => by
    have := mem_insertAll (a := a) (y := y) (L := xs) (c := insertBefore x a c)
    simp only [insertAll, List.foldl_cons] at this ⊢
    rw [this, mem_insertBefore, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem mem_addMissing {y : Nd} : ∀ {L c : List Nd}, y ∈ addMissing L c ↔ y ∈ L ∨ y ∈ c
  | [], c => by simp [addMissing]
  | x :: xs, c => by
    have ih := mem_addMissing (y := y) (L := xs) (c := c)
    simp only [addMissing]
    split
    · rename_i h
      rw [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact .inl (.inr h1)
        · exact .inr h1
      · rintro ((h1 | h1) | h1)
        · subst h1; exact ih.mp h
        · exact .inl h1
        · exact .inr h1
    · split
      · simp only [List.mem_append, List.mem_singleton, addMissing]
        exact or_comm
      · rw [mem_insertBefore, ih, List.mem_cons (a := y) (b := x), or_assoc]

theorem addMissing_same : ∀ {L c : List Nd}, (∀ x ∈ L, x ∈ c) → addMissing L c = c
  | [], _, _ => rfl
  | x :: xs, c, h => by
    simp only [addMissing, addMissing_same (L := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rw [ite_eq_left]
    rw [List.contains_iff_mem]; exact h x (List.mem_cons_self ..)

/-! ## Two kinds of nodes -/

section
variable {f : Nd → Bool}

theorem filter_insertBefore_out {x a : Nd} (hx : f x = false) : ∀ c : List Nd,
    (insertBefore x a c).filter f = c.filter f
  | [] => by simp [insertBefore, hx]
  | y :: ys => by
    unfold insertBefore
    split
    · simp [hx]
    · simp only [List.filter_cons, filter_insertBefore_out hx ys]

theorem filter_insertBefore_in {x a : Nd} (hx : f x = true) (ha : f a = true) : ∀ c : List Nd,
    (insertBefore x a c).filter f = insertBefore x a (c.filter f)
  | [] => by simp [insertBefore, hx]
  | y :: ys => by
    by_cases h : y = a
    · subst h; simp [insertBefore, hx, ha]
    · simp only [insertBefore, ite_eq_right h, List.filter_cons]
      split
      · simp only [insertBefore, ite_eq_right h, filter_insertBefore_in hx ha ys]
      · exact filter_insertBefore_in hx ha ys

theorem filter_insertAll_out {a : Nd} : ∀ (L c : List Nd), (∀ x ∈ L, f x = false) → (insertAll L a c).filter f = c.filter f
  | [], _, _ => rfl
  | x :: xs, c, h => by
    have := filter_insertAll_out (a := a) xs (insertBefore x a c) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [insertAll, List.foldl_cons] at this ⊢
    rw [this, filter_insertBefore_out (h x (List.mem_cons_self ..))]

theorem filter_insertAll_in {a : Nd} (ha : f a = true) : ∀ (L c : List Nd), (∀ x ∈ L, f x = true) →
    (insertAll L a c).filter f = insertAll L a (c.filter f)
  | [], _, _ => rfl
  | x :: xs, c, h => by
    have := filter_insertAll_in ha xs (insertBefore x a c) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [insertAll, List.foldl_cons] at this ⊢
    rw [this, filter_insertBefore_in (h x (List.mem_cons_self ..)) ha]

theorem filter_addMissing_out : ∀ (L c : List Nd), (∀ x ∈ L, f x = false) → (addMissing L c).filter f = c.filter f
  | [], _, _ => rfl
  | x :: xs, c, h => by
    have ih := filter_addMissing_out xs c fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    simp only [addMissing]
    split
    · exact ih
    · split
      · rw [List.filter_append, ih]; simp [hx]
      · rw [filter_insertBefore_out hx, ih]

theorem filter_addMissing_in : ∀ (L c : List Nd), (∀ x ∈ L, f x = true) → (addMissing L c).filter f = addMissing L (c.filter f)
  | [], _, _ => rfl
  | x :: xs, c, h => by
    have ih := filter_addMissing_in xs c fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    have hc : (addMissing xs c).contains x = (addMissing xs (c.filter f)).contains x := by
      rw [← ih, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
      simp [hx]
    simp only [addMissing, hc]
    split
    · exact ih
    · cases xs with
      | nil => simp only [List.filter_append, ih]; simp [hx]
      | cons a as =>
        simp only
        rw [filter_insertBefore_in hx (h a (by simp)), ih]

end

/-! ## The nodes of a tree -/

theorem weave_perm : ∀ (s : List Bool) (ns : List Nd) (bs : List (List Nd)) (x : Nd), x ∈ weave s ns bs ↔ x ∈ ns ∨ x ∈ bs.flatten
  | [], ns, bs, x => by simp [weave]
  | true :: s, [], bs, x => by simp [weave]
  | true :: s, n :: ns, bs, x => by simp only [weave, List.mem_cons, weave_perm s ns bs x, or_assoc]
  | false :: s, ns, [], x => by simp [weave]
  | false :: s, ns, b :: bs, x => by
    simp only [weave, List.mem_append, weave_perm s ns bs x, List.flatten_cons]
    constructor
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem mem_nodesS_shown {n k : Nat} {sh i f : Bool} {ns : List Nat} {kids : List Eff} :
    (n, true) ∈ nodesS true (.mk k sh i f ns kids) ↔ sh = true ∧ (n ∈ ns ∨ (n, true) ∈ nodesEL true kids) := by
  cases sh with
  | true => simp [nodesS]
  | false =>
    simp only [nodesS, Bool.and_false, List.mem_append, List.mem_map, Prod.mk.injEq, Bool.false_eq_true, and_false, exists_false,
      false_or, false_and, iff_false]
    intro h
    have := Pkg15Components08.nodesEL_false kids _ h
    cases this

mutual
theorem laySub_own (k : Nat) (ts : List Tmpl) (n k' : Nat) : ∀ x : Sub,
    Nd.own k' n ∈ laySub k ts x ↔ k' = k ∧ (n, true) ∈ nodesS true x
  | .mk j sh i f ns kids => by
    rw [mem_nodesS_shown]
    unfold laySub
    split
    · rename_i hs
      rw [weave_perm, layBlocks_own k n k' kids]
      simp only [List.mem_map, Nd.own.injEq, hs, true_and]
      constructor
      · rintro (⟨m, h1, rfl, rfl⟩ | ⟨rfl, h⟩)
        · exact ⟨rfl, .inl h1⟩
        · exact ⟨rfl, .inr h⟩
      · rintro ⟨rfl, h | h⟩
        · exact .inl ⟨n, h, rfl, rfl⟩
        · exact .inr ⟨rfl, h⟩
    · rename_i hs; simp [hs]

theorem laySubs_own (k : Nat) (b : Blk) (n k' : Nat) : ∀ xs : List Sub,
    Nd.own k' n ∈ laySubs k b xs ↔ k' = k ∧ (n, true) ∈ nodesSL true xs
  | [] => by simp [laySubs, nodesSL]
  | x :: xs => by
    simp only [laySubs, nodesSL, List.mem_append, laySub_own k _ n k' x, laySubs_own k b n k' xs, and_or_left]

theorem layBlocks_own (k : Nat) (n k' : Nat) : ∀ es : List Eff,
    Nd.own k' n ∈ (layBlocks k es).flatten ↔ k' = k ∧ (n, true) ∈ nodesEL true es
  | [] => by simp [layBlocks, nodesEL]
  | .user _ :: es => by simp only [layBlocks, nodesEL, nodesE, List.nil_append]; exact layBlocks_own k n k' es
  | .block b _ subs :: es => by
    simp only [layBlocks, nodesEL, nodesE, List.flatten_cons, List.mem_append, laySubs_own k b n k' subs, layBlocks_own k n k' es,
      List.mem_singleton, reduceCtorEq, or_false, and_or_left]
end

theorem layTrees_own (k : Nat) (ts : List Tmpl) (n k' : Nat) : ∀ xs : List Sub,
    Nd.own k' n ∈ layTrees k ts xs ↔ k' = k ∧ (n, true) ∈ nodesSL true xs
  | [] => by simp [layTrees, nodesSL]
  | x :: xs => by
    simp only [layTrees, nodesSL, List.mem_append, laySub_own k _ n k' x, layTrees_own k ts n k' xs, and_or_left]

/-- A node of the content of the root `k`: a node of an instance, or the anchor of a block. See sec-mount. -/
def Nd.content (k : Nat) : Nd → Bool
  | .own k' _ | .cut k' _ => k' == k
  | _ => false

mutual
theorem laySub_content (k : Nat) (ts : List Tmpl) : ∀ x : Sub, ∀ y ∈ laySub k ts x, y.content k = true
  | .mk j sh i f ns kids, y, hy => by
    unfold laySub at hy
    split at hy
    · rw [weave_perm] at hy
      rcases hy with hy | hy
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; simp [Nd.content]
      · exact layBlocks_content k kids y hy
    · simp at hy

theorem laySubs_content (k : Nat) (b : Blk) : ∀ xs : List Sub, ∀ y ∈ laySubs k b xs, y.content k = true
  | [], y, hy => by simp [laySubs] at hy
  | x :: xs, y, hy => by
    simp only [laySubs, List.mem_append] at hy
    rcases hy with hy | hy
    · exact laySub_content k _ x y hy
    · exact laySubs_content k b xs y hy

theorem layBlocks_content (k : Nat) : ∀ es : List Eff, ∀ y ∈ (layBlocks k es).flatten, y.content k = true
  | [], y, hy => by simp [layBlocks] at hy
  | .user _ :: es, y, hy => layBlocks_content k es y (by simpa [layBlocks] using hy)
  | .block b _ subs :: es, y, hy => by
    simp only [layBlocks, List.flatten_cons, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | hy
    · exact laySubs_content k b subs y hy
    · subst hy; simp [Nd.content]
    · exact layBlocks_content k es y hy
end

theorem layTrees_content (k : Nat) (ts : List Tmpl) : ∀ xs : List Sub, ∀ y ∈ layTrees k ts xs, y.content k = true
  | [], y, hy => by simp [layTrees] at hy
  | x :: xs, y, hy => by
    simp only [layTrees, List.mem_append] at hy
    rcases hy with hy | hy
    · exact laySub_content k _ x y hy
    · exact layTrees_content k ts xs y hy

theorem Nd.content_of {k : Nat} {y : Nd} (h : y.content k = true) : y.of k = true := by
  cases y <;> simp_all [Nd.content, Nd.of]

theorem Nd.content_ne {k k' : Nat} {y : Nd} (h : y.content k = true) : y ≠ .aux k' := by
  rintro rfl; simp [Nd.content] at h

theorem Nd.of_unique {k k' : Nat} {y : Nd} (h : y.of k = true) (h' : y.of k' = true) : k = k' := by
  cases y <;> simp_all [Nd.of]

theorem Root.lay_of (r : Root) (w : World) : ∀ y ∈ r.lay w, y.of r.key = true := fun y hy =>
  Nd.content_of (layTrees_content _ _ _ y hy)

/-! ## The change of the content of a root -/

/-- The nodes of the root in its target: those of its content, and its auxiliary node while it is not destroyed.
    See sec-mount. -/
def Root.nodes (r : Root) (w : World) : List Nd := r.lay w ++ if r.tail && !w.roots.isEmpty then [.aux r.key] else []

theorem Root.nodes_of (r : Root) (w : World) : ∀ y ∈ r.nodes w, y.of r.key = true := by
  intro y hy
  simp only [Root.nodes, List.mem_append] at hy
  rcases hy with hy | hy
  · exact r.lay_of w y hy
  · split at hy
    · simp only [List.mem_singleton] at hy; subst hy; simp [Nd.of]
    · simp at hy

/-- `move` does not touch the nodes of other roots and of the page. -/
theorem move_out {r : Root} {w : World} {f : Nd → Bool} (hf : ∀ y, y.of r.key = true → f y = false) (c : List Nd) :
    (move r w c).filter f = c.filter f := by
  have h1 : (addMissing (r.lay w) (c.filter fun y => !((r.lay r.w).contains y && !(r.lay w).contains y))).filter f = c.filter f := by
    rw [filter_addMissing_out _ _ fun x hx => hf x (r.lay_of w x hx), List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    cases hy : f y with
    | false => simp
    | true =>
      have : (r.lay r.w).contains y = false := by
        rw [Bool.eq_false_iff]; intro hc
        rw [List.contains_iff_mem] at hc
        rw [hf y (r.lay_of _ y hc)] at hy; cases hy
      simp only [this, Bool.false_and, Bool.not_false, Bool.and_true]
  unfold move
  dsimp only
  split
  · rw [List.filter_filter]
    rw [← h1]
    refine List.filter_congr fun y _ => ?_
    cases hy : f y with
    | false => simp
    | true =>
      have : y ≠ .aux r.key := by rintro rfl; rw [hf _ (by simp [Nd.of])] at hy; cases hy
      simp [this]
  · exact h1

/-- `move` acts on a selection of the child nodes with all nodes of the root as on all of them. -/
theorem move_in {r : Root} {w : World} {f : Nd → Bool} (hf : ∀ y, y.of r.key = true → f y = true) (c : List Nd) :
    (move r w c).filter f = move r w (c.filter f) := by
  unfold move
  dsimp only
  have h1 : (addMissing (r.lay w) (c.filter fun y => !((r.lay r.w).contains y && !(r.lay w).contains y))).filter f =
      addMissing (r.lay w) ((c.filter f).filter fun y => !((r.lay r.w).contains y && !(r.lay w).contains y)) := by
    rw [filter_addMissing_in _ _ fun x hx => hf x (r.lay_of w x hx), List.filter_filter, List.filter_filter]
    congr 1
    exact List.filter_congr fun y _ => Bool.and_comm ..
  split
  · rw [← h1, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun y _ => Bool.and_comm ..
  · exact h1

theorem lay_nil {r : Root} {w : World} (h : w.roots = []) : r.lay w = [] := by simp [Root.lay, h, layTrees]

theorem nodes_nil {r : Root} {w : World} (h : w.roots = []) : r.nodes w = [] := by simp [Root.nodes, lay_nil h, h]

/-- After `move` the nodes of the root are those of the new content (component.unmount). -/
theorem move_mem {r : Root} {w : World} {c : List Nd} (h : ∀ y, y.of r.key = true → (y ∈ c ↔ y ∈ r.nodes r.w))
    (hw : r.w.roots = [] → w.roots = []) : ∀ y, y.of r.key = true → (y ∈ move r w c ↔ y ∈ r.nodes w) := by
  intro y hy
  have h1 : y ∈ addMissing (r.lay w) (c.filter fun y => !((r.lay r.w).contains y && !(r.lay w).contains y)) ↔
      y ∈ r.lay w ∨ (y ∈ r.nodes r.w ∧ y ∉ r.lay r.w) := by
    have hb : (!((r.lay r.w).contains y && !(r.lay w).contains y)) = true ↔ y ∉ r.lay r.w ∨ y ∈ r.lay w := by
      rw [← List.contains_iff_mem, ← List.contains_iff_mem]
      cases (r.lay r.w).contains y <;> cases (r.lay w).contains y <;> simp
    rw [mem_addMissing, List.mem_filter, h y hy, hb]
    constructor
    · rintro (h1 | ⟨h1, h2 | h2⟩)
      · exact .inl h1
      · exact .inr ⟨h1, h2⟩
      · exact .inl h2
    · rintro (h1 | ⟨h1, h2⟩)
      · exact .inl h1
      · exact .inr ⟨h1, .inl h2⟩
  have h2 : (y ∈ r.nodes r.w ∧ y ∉ r.lay r.w) ↔ (r.tail = true ∧ r.w.roots ≠ [] ∧ y = .aux r.key) := by
    simp only [Root.nodes, List.mem_append]
    constructor
    · rintro ⟨h3 | h3, h4⟩
      · exact absurd h3 h4
      · split at h3
        · rename_i ht
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ht
          exact ⟨ht.1, ht.2, by simpa using h3⟩
        · simp at h3
    · rintro ⟨h3, h4, rfl⟩
      refine ⟨.inr ?_, fun hc => Nd.content_ne (layTrees_content _ _ _ _ hc) rfl⟩
      rw [ite_eq_left (by simp [h3, h4])]; simp
  unfold move
  dsimp only
  split
  · rename_i he
    rw [List.isEmpty_iff] at he
    rw [nodes_nil he, List.mem_filter, h1, lay_nil he, h2]
    simp only [List.not_mem_nil, false_or, bne_iff_ne, ne_eq, iff_false]
    rintro ⟨⟨_, _, h3⟩, h4⟩
    exact h4 h3
  · rename_i he
    rw [List.isEmpty_iff] at he
    rw [h1, h2]
    simp only [Root.nodes, List.mem_append]
    constructor
    · rintro (h3 | ⟨h3, _, rfl⟩)
      · exact .inl h3
      · exact .inr (by rw [ite_eq_left (by simp [h3, he])]; simp)
    · rintro (h3 | h3)
      · exact .inl h3
      · split at h3
        · rename_i ht
          simp only [Bool.and_eq_true] at ht
          exact .inr ⟨ht.1, fun hc => he (hw hc), by simpa using h3⟩
        · simp at h3

/-- If the content does not change, no child node changes. -/
theorem move_same {r : Root} {w : World} {c : List Nd} (h : ∀ y, y.of r.key = true → (y ∈ c ↔ y ∈ r.nodes r.w))
    (hw : w.roots = r.w.roots) : move r w c = c := by
  have hl : r.lay w = r.lay r.w := by simp [Root.lay, hw]
  have hf : (c.filter fun y => !((r.lay r.w).contains y && !(r.lay r.w).contains y)) = c := by
    rw [List.filter_eq_self]; intro y _; cases (r.lay r.w).contains y <;> rfl
  unfold move
  simp only [hl, hf]
  rw [addMissing_same fun x hx => (h x (r.lay_of _ x hx)).mpr (by simp [Root.nodes, hx])]
  split
  · rename_i he
    rw [List.isEmpty_iff, hw] at he
    rw [List.filter_eq_self]
    intro y hy
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    have := (h _ (by simp [Nd.of])).mp hy
    rw [nodes_nil he] at this; simp at this
  · rfl

end SvelteRender.Pkg15Components09
